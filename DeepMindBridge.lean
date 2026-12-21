import SymmetricConjecture2
import DeepMindStatement

/-! The symmetric restriction of Google DeepMind's Conjecture 2.
The definitions in DeepMindStatement.lean are checked against the pinned source.
The proof below introduces no assumptions about existence or about identification
of the vector fields, the measures or the leading eigenspace. -/

open MeasureTheory Metric Real Set Topology
open scoped InnerProductSpace Matrix ENNReal
noncomputable section
namespace Papers.arxiv_2411_04990
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {d n : ℕ}

private theorem inclusive_sum {M : Type*} [AddCommMonoid M]
    (i : Fin (n+1)) (f : Fin (n+1) → M) :
    ∑ j ∈ Finset.Iic i, f j = f i + ∑ j : Fin i.val, f (CSA.before i j) := by
  rw [Finset.Iic_eq_cons_Iio, Finset.sum_cons]
  congr 1
  symm
  refine Finset.sum_bij (fun j _ => CSA.before i j) ?_ ?_ ?_ ?_
  · exact fun j _ => Finset.mem_Iio.mpr (CSA.earlier i j)
  · intro j _ k _ h
    exact Fin.ext (congrArg (@Fin.val (n+1)) h)
  · intro j hj
    have hij : j < i := Finset.mem_Iio.mp hj
    exact ⟨⟨j.val,hij⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    rfl

theorem causal_field_eq_drift (β : ℝ) (Q K V : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin (n+1) → EuclideanSpace ℝ (Fin d)) (i : Fin (n+1)) (hi : ‖x i‖ = 1) :
    causalAttentionField β Q K V x i =
    CSA.drift β (matrixToCLM Q).toLinearMap (matrixToCLM K).toLinearMap
      (matrixToCLM V).toLinearMap x i := by
  unfold causalAttentionField tangentProj
  rw [hi, one_pow, div_one]
  unfold causalAttentionZ
  rw [inclusive_sum, inclusive_sum, smul_add, Finset.smul_sum]
  simp only [CSA.drift, CSA.drive, CSA.bilinear, ContinuousLinearMap.coe_coe,
    smul_smul, div_eq_inv_mul]

theorem to_csa_flow {β : ℝ} {Q K V : Matrix (Fin d) (Fin d) ℝ}
    {x : ℝ → Fin (n+1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hx : IsCausalAttentionSolution β Q K V x) :
    CSA.CSAFlow β (matrixToCLM Q).toLinearMap (matrixToCLM K).toLinearMap
      (matrixToCLM V).toLinearMap (x 0) (fun t i => (x t i).val) := by
  have unit (i : Fin (n+1)) (t : ℝ) : ‖(x t i).val‖ = 1 := by
    simp
  refine ⟨fun _ => rfl, fun i t _ => unit i t, ?_⟩
  intro i t _
  rw [← causal_field_eq_drift β Q K V (fun j => (x t j).val) i (unit i t)]
  exact hx t i

private theorem top_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : E →ₗ[ℝ] E} {l : ℝ} (hs : V.IsSymmetric)
    (hstrict : ∀ z ∈ (Module.End.eigenspace V l)ᗮ, z ≠ 0 → ⟪V z, z⟫_ℝ < l * ‖z‖ ^ 2)
    (r : ℝ) (hr : Module.End.HasEigenvalue V r) : r ≤ l := by
  by_contra! h
  obtain ⟨v,hv⟩ := hr.exists_hasEigenvector
  have ho : v ∈ (Module.End.eigenspace V l)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have e := hs u v
    rw [Module.End.mem_eigenspace_iff.mp hu, hv.apply_eq_smul, real_inner_smul_left,
      real_inner_smul_right] at e
    exact (mul_eq_zero.mp (show (l-r)*⟪u,v⟫_ℝ = 0 by rw [sub_mul, e, sub_self])).resolve_left
      (sub_ne_zero.mpr h.ne)
  have he := hstrict v ho hv.2
  rw [hv.apply_eq_smul, real_inner_smul_left, real_inner_self_eq_norm_sq] at he
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right h.le (sq_nonneg _))) he

private theorem uniform_product (n : ℕ) [NeZero d] :
    Measure.pi (fun _ : Fin n => TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      (((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ)⁻¹)^n •
        Measure.pi (fun _ : Fin n => (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) := by
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  change Measure.pi (fun _ : Fin n => (σ univ)⁻¹ • σ) = _
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, σ]

/-- Every solution in the exact matrix-and-sphere formulation has the claimed
limit under the original hypotheses and symmetry of the value operator. -/
theorem symmetric_multi_top (d n : ℕ) :
    SymmetricConjectureMultiTopEigenvalueClustering d n := by
  intro hd hn
  cases n with
  | zero => omega
  | succ k =>
    haveI : NeZero d := ⟨by omega⟩
    intro β Q K V l L hs hp hm hL _hinv hstrict _hroots
    subst L
    have hmax := top_bound hs hstrict
    have main := (CSA.symmetric_conjecture_two hs hp hmax hm β (matrixToCLM Q).toLinearMap
      (matrixToCLM K).toLinearMap k volume).2
    rw [uniform_product]
    apply Measure.ae_smul_measure
    filter_upwards [main] with u hu
    intro i₀ hi y₁ hy _hy
    subst i₀
    subst y₁
    intro ξ x h0 hx j
    have flow := to_csa_flow hx
    rw [h0] at flow
    exact hu.2 _ flow j

end Papers.arxiv_2411_04990
end
#print axioms Papers.arxiv_2411_04990.symmetric_multi_top
