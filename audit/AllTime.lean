import Specification
import DeepMindBridge

/-!
Test the quantifier over solutions in the DeepMind statement. Even before
imposing the spectral hypotheses, each starting list admits a sphere-valued
trajectory satisfying the equation at *every real time*.
-/
noncomputable section
namespace AttentionAudit
open MeasureTheory Metric Set Papers.arxiv_2411_04990
open scoped InnerProductSpace ContDiff Pointwise NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {d n : ℕ}

-- Use the radial formula without division away from the sphere.
private def mean (β : ℝ) (Q K V : Mat d) (x : State d n) (i : Fin n) :=
  (causalAttentionZ β Q K x i)⁻¹ •
    ∑ j ∈ Finset.Iic i, Real.exp (β * ⟪matrixToCLM Q (x i), matrixToCLM K (x j)⟫_ℝ) •
      matrixToCLM V (x j)

private def rhs (β : ℝ) (Q K V : Mat d) (x : State d n) (i : Fin n) :=
  mean β Q K V x i - ⟪x i, mean β Q K V x i⟫_ℝ • x i

attribute [local fun_prop] ContDiff.inner

private theorem mean_smooth (β : ℝ) (Q K V : Mat d) (i : Fin n) :
    ContDiff ℝ ω (fun x : State d n => mean β Q K V x i) := by
  have pos (x : State d n) : 0 < causalAttentionZ β Q K x i :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨i, Finset.mem_Iic.mpr le_rfl⟩
  have dz : ContDiff ℝ ω (fun x : State d n => causalAttentionZ β Q K x i) := by
    unfold causalAttentionZ
    fun_prop
  exact (dz.inv (fun x => (pos x).ne')).smul (by fun_prop)

-- Uniqueness for f' = c(t) f on the interval between zero and T, in either order.
private theorem zero_on_line (f c : ℝ → ℝ) (hc : Continuous c)
    (df : ∀ t, HasDerivAt f (c t * f t) t) (h0 : f 0 = 0) (T : ℝ) : f T = 0 := by
  let r := |T| + 1
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn hc.continuousOn
  have hK (t) (ht : t ∈ Ioo (-r) r) :
      LipschitzOnWith (Real.toNNReal B) (fun u : ℝ => c t * u) univ := by
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm_sub, ← mul_sub, norm_mul, dist_eq_norm_sub]
    exact mul_le_mul_of_nonneg_right
      ((hB t (Ioo_subset_Icc_self ht)).trans (Real.le_coe_toNNReal B)) (norm_nonneg _)
  exact ODE_solution_unique_of_mem_Ioo (v := fun t u => c t * u) (f := f)
    (g := fun _ => 0) (s := fun _ => univ) hK
    (show (0:ℝ) ∈ Ioo (-r) r from ⟨neg_neg_of_pos hr, hr⟩)
    (fun t _ => ⟨df t, trivial⟩)
    (fun t _ => ⟨by simpa using hasDerivAt_const t (0:ℝ), trivial⟩)
    h0 (abs_lt.mp (lt_add_one _))

theorem all_time (β : ℝ) (Q K V : Mat d) (u : Fin n → Sphere d) :
    ∃ x : ℝ → Fin n → Sphere d, x 0 = u ∧ IsCausalAttentionSolution β Q K V x := by
  have sf : ContDiff ℝ ω (rhs β Q K V : State d n → State d n) := by
    have sm := mean_smooth (n := n) β Q K V
    apply contDiff_pi.mpr
    intro i
    exact (sm i).sub (((contDiff_apply ℝ (Space d) i).inner ℝ (sm i)).smul (contDiff_apply ℝ (Space d) i))
  obtain ⟨_,_,lip,bdd⟩ := CSA.cutoff sf
  obtain ⟨X,h0,h⟩ := CSA.whole lip bdd (fun i => (u i).val)
  have cx : Continuous X := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have unit (t : ℝ) (i : Fin n) : ‖X t i‖ = 1 := by
    let f := fun s => ‖X s i‖ ^ 2 - 1
    let c := fun s => -2 * CSA.cut (X s) * ⟪X s i, mean β Q K V (X s) i⟫_ℝ
    have cc : Continuous c :=
      (continuous_const.mul (CSA.cut_continuous.comp cx)).mul
        ((continuous_apply i |>.comp cx).inner ((mean_smooth β Q K V i).continuous.comp cx))
    have df (s) : HasDerivAt f (c s * f s) s := by
      convert (hasDerivAt_pi.mp (h s) i).norm_sq.sub_const 1 using 1
      simp only [c, f, Pi.smul_apply, rhs, real_inner_smul_right, inner_sub_right,
        real_inner_self_eq_norm_sq]
      ring
    have hz : f 0 = 0 := by simp [f, h0]
    have key : ‖X t i‖ ^ 2 - 1 = 0 := zero_on_line f c cc df hz t
    nlinarith [norm_nonneg (X t i)]
  refine ⟨fun t i => ⟨X t i, by simp [unit]⟩, ?_, ?_⟩
  · funext i
    exact Subtype.ext (congrFun h0 i)
  · intro t i
    have e := CSA.cut_one (show ‖X t‖ ≤ 1 from
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => le_of_eq (unit t j))
    have dx := h t
    rw [e, one_smul] at dx
    change HasDerivAt (fun s => X s i) (causalAttentionField β Q K V (X t) i) t
    unfold causalAttentionField tangentProj
    rw [unit t i, one_pow, div_one]
    exact hasDerivAt_pi.mp dx i

end AttentionAudit
#print axioms AttentionAudit.all_time
