import CheckPaper
import AllTime

/-! A concrete non-vacuity test from the paper, §1.1.
There are three tokens, two leading dimensions and two distinct lower eigenvalues.
-/
noncomputable section
namespace AttentionAudit.Example
open MeasureTheory Set Papers.arxiv_2411_04990
open scoped Matrix InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 800000

def values : Fin 4 → ℝ := ![1, 1, 1/2, -1]
def V : Mat 4 := Matrix.diagonal values
def L := Module.End.eigenspace V.toEuclideanLin (1 : ℝ)

private theorem act (z : Space 4) (i : Fin 4) :
    V.toEuclideanLin z i = values i * z i := by
  simp [V, Matrix.toEuclideanLin_apply, Matrix.mulVec_diagonal]

private theorem mem (z : Space 4) : z ∈ L ↔ z 2 = 0 ∧ z 3 = 0 := by
  unfold L
  rw [Module.End.mem_eigenspace_iff, one_smul]
  constructor
  · intro h
    have a := (act z 2).symm.trans (congrArg (fun x : Space 4 => x 2) h)
    have b := (act z 3).symm.trans (congrArg (fun x : Space 4 => x 3) h)
    change (1/2 : ℝ) * z 2 = z 2 at a
    change (-1 : ℝ) * z 3 = z 3 at b
    constructor <;> linarith
  · rintro ⟨a,b⟩
    ext i
    rw [act]
    fin_cases i <;> simp [values,a,b]

def liftPair (p : ℝ × ℝ) : Space 4 := WithLp.toLp 2 ![p.1, p.2, 0, 0]

private theorem in_plane (p : ℝ × ℝ) : liftPair p ∈ L :=
  (mem _).mpr ⟨rfl,rfl⟩

private def plane : (ℝ × ℝ) ≃ₗ[ℝ] L where
  toFun p := ⟨liftPair p, in_plane p⟩
  invFun v := (v.val 0, v.val 1)
  left_inv _ := rfl
  right_inv v := by
    obtain ⟨a,b⟩ := (mem _).mp v.property
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [liftPair, a, b]
  map_add' x y := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [liftPair]
  map_smul' c x := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [liftPair]

theorem rank : Module.finrank ℝ L = 2 := by
  rw [← plane.finrank_eq, Module.finrank_prod, Module.finrank_self]

private theorem strict (z : Space 4) (hz : z ∈ Lᗮ) (hn : z ≠ 0) :
    ⟪V.toEuclideanLin z,z⟫_ℝ < (1:ℝ) * ‖z‖ ^ 2 := by
  have a : z 0 = 0 := by
    simpa [liftPair, PiLp.inner_apply, Fin.sum_univ_succ] using hz _ (in_plane (1,0))
  have b : z 1 = 0 := by
    simpa [liftPair, PiLp.inner_apply, Fin.sum_univ_succ] using hz _ (in_plane (0,1))
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hn)
  rw [← real_inner_self_eq_norm_sq] at hp ⊢
  simp [PiLp.inner_apply, Fin.sum_univ_succ, act, values, a, b] at hp ⊢
  nlinarith [sq_nonneg (z 3)]

private theorem roots (z : ℂ)
    (hz : Polynomial.aeval z (V.charpoly.map (algebraMap ℝ ℂ)) = 0) :
    z.re ≤ (1 : ℝ) := by
  simp [V, Matrix.charpoly_diagonal, Fin.prod_univ_succ, values,
    mul_eq_zero, sub_eq_zero] at hz
  rcases hz with h|h|h
  · rw [h]; norm_num
  · rw [h]; norm_num
  · have hh := congrArg Complex.re h
    norm_num at hh
    linarith

theorem upper (r : ℝ) (hr : Module.End.HasEigenvalue V.toEuclideanLin r) : r ≤ 1 := by
  obtain ⟨z,hz⟩ := hr.exists_hasEigenvector
  by_contra! h
  apply hz.2
  apply PiLp.ext
  intro i
  have key := (act z i).symm.trans (congrArg (fun x : Space 4 => x i) hz.apply_eq_smul)
  change values i * z i = r * z i at key
  have hi : values i ≤ 1 := by fin_cases i <;> norm_num [values]
  exact (mul_eq_zero.mp (show (values i - r) * z i = 0 by rw [sub_mul, key, sub_self])).resolve_left
    (sub_ne_zero.mpr (hi.trans_lt h).ne)

-- Supply every premise of the *ported* conjecture, including those redundant
-- under symmetry, with no free hypotheses on scores or on a trajectory.
theorem specialized (β : ℝ) (Q K : Mat 4) :
    ∀ᵐ u : Fin 3 → Sphere 4 ∂law 4 3,
      L.starProjection (u 0).val ≠ 0 ∧
      (∃ x : ℝ → Fin 3 → Sphere 4, x 0 = u ∧ IsCausalAttentionSolution β Q K V x) ∧
      ∀ x : ℝ → Fin 3 → Sphere 4, x 0 = u → IsCausalAttentionSolution β Q K V x →
        ∀ i, Filter.Tendsto (fun t => (x t i).val) Filter.atTop
          (nhds (‖L.starProjection (u 0).val‖⁻¹ • L.starProjection (u 0).val)) := by
  have hs : V.toEuclideanLin.IsSymmetric := Matrix.isHermitian_iff_isSymmetric.mp
    (show Vᴴ = V by rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact Matrix.diagonal_transpose _)
  have main := symmetric_multi_top 4 3 (by decide) (by decide) β Q K V 1 L hs
    zero_lt_one (le_of_eq rank.symm) rfl (hs.invariant_orthogonalComplement_eigenspace 1) strict roots
  have nz := (paper 4 3 (by decide) (by decide) 0 V 1 (Matrix.diagonal_transpose _)
    zero_lt_one upper (le_of_eq rank.symm)).2.2
  change ∀ᵐ u : Fin 3 → Sphere 4 ∂law 4 3, _ at main
  filter_upwards [main,nz] with u hu hn
  exact ⟨hn.1, all_time β Q K V u, hu 0 rfl _ rfl hn.1⟩

-- Coordinates of three projections with consistently oriented pairwise
-- determinants. This is an open condition, unlike lying exactly in L.
private def area (a b : Space 4) : ℝ := a 0 * b 1 - a 1 * b 0

private def p (u : Fin 3 → Sphere 4) (i : Fin 3) : Space 4 :=
  L.starProjection (u i).val

private def patch : Set (Fin 3 → Sphere 4) :=
  {u | 0 < area (p u 0) (p u 1) ∧ 0 < area (p u 1) (p u 2) ∧ 0 < area (p u 2) (p u 0)}

private theorem patch_open : IsOpen patch := by
  have hc (i j : Fin 3) : Continuous (fun u => area (p u i) (p u j)) := by
    unfold area p
    fun_prop
  exact (isOpen_lt continuous_const (hc 0 1)).inter
    ((isOpen_lt continuous_const (hc 1 2)).inter (isOpen_lt continuous_const (hc 2 0)))

private theorem patch_nonempty : patch.Nonempty := by
  let v : Fin 3 → Space 4 := ![liftPair (1,0), liftPair (0,1), liftPair (-3/5,-4/5)]
  have unit (i : Fin 3) : ‖v i‖ = 1 := by
    have hh : ‖v i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      fin_cases i <;> norm_num [v, liftPair, PiLp.inner_apply, Fin.sum_univ_succ]
    nlinarith [norm_nonneg (v i)]
  let u : Fin 3 → Sphere 4 := fun i => ⟨v i, by simp [unit]⟩
  have eq (i : Fin 3) : p u i = v i := by
    apply Submodule.starProjection_eq_self_iff.mpr
    fin_cases i <;> exact in_plane _
  refine ⟨u, ?_⟩
  simp only [patch, mem_setOf_eq, eq]
  change 0 < (1:ℝ)*1 - 0*0 ∧ 0 < 0*(-4/5) - 1*(-3/5) ∧ 0 < (-3/5)*0 - (-4/5)*1
  norm_num

private theorem patch_fails {u : Fin 3 → Sphere 4} (hu : u ∈ patch) :
    ¬ ∃ w : Space 4, ∀ i, 0 < ⟪w,p u i⟫_ℝ := by
  rintro ⟨w, hw⟩
  obtain ⟨a,b,c⟩ := hu
  have z (i : Fin 3) : p u i 2 = 0 ∧ p u i 3 = 0 :=
    (mem _).mp (by simp [p])
  have rel : area (p u 0) (p u 1) * ⟪w,p u 2⟫_ℝ +
      area (p u 1) (p u 2) * ⟪w,p u 0⟫_ℝ +
      area (p u 2) (p u 0) * ⟪w,p u 1⟫_ℝ = 0 := by
    simp [area, PiLp.inner_apply, Fin.sum_univ_succ, (z _).1, (z _).2]
    ring
  exact (add_pos (add_pos (mul_pos a (hw 2)) (mul_pos b (hw 0))) (mul_pos c (hw 1))).ne' rel

-- A nonempty open patch of the sphere sweeps out a nonempty open set
-- in the punctured unit ball. Use the definition of the surface measure.
private theorem full_support : (law 4 3).IsOpenPosMeasure := by
  let μ := (volume : Measure (Space 4))
  haveI hp : μ.toSphere.IsOpenPosMeasure := by
    constructor
    intro s hs hn
    rw [μ.toSphere_apply' hs.measurableSet,
        ← μ.toSphere_apply_aux s (⟨1, mem_Ioi.mpr one_pos⟩ : Ioi (0 : ℝ))]
    apply mul_ne_zero (by simp [Space])
    apply IsOpen.measure_ne_zero
    · exact isOpen_compl_singleton.isOpenMap_subtype_val _
        ((hs.prod isOpen_Iio).preimage (homeomorphUnitSphereProd (Space 4)).continuous)
    · obtain ⟨x,hx⟩ := hn
      let y : Ioi (0 : ℝ) := ⟨1/2, by norm_num⟩
      have hy : y < (⟨1, mem_Ioi.mpr one_pos⟩ : Ioi (0 : ℝ)) := by
        change (1:ℝ)/2 < 1
        norm_num
      apply Set.Nonempty.image
      refine ⟨(homeomorphUnitSphereProd (Space 4)).symm (x,y), ?_⟩
      rw [mem_preimage, Homeomorph.apply_symm_apply]
      exact ⟨hx,hy⟩
  haveI : ((μ.toSphere univ)⁻¹ • μ.toSphere).IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top μ.toSphere _))
  haveI : IsProbabilityMeasure ((μ.toSphere univ)⁻¹ • μ.toSphere) :=
    ⟨by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
        (measure_ne_top μ.toSphere _)⟩
  exact Measure.pi.isOpenPosMeasure (fun _ : Fin 3 => (μ.toSphere univ)⁻¹ • μ.toSphere)

-- Positive mass of actual converging solutions outside the common
-- half-space hypothesis. No probability formula is assumed.
theorem positive_measure_without_half_space (β : ℝ) (Q K : Mat 4) :
    0 < law 4 3 {u |
      (¬ ∃ w : Space 4, ∀ i, 0 < ⟪w,L.starProjection (u i).val⟫_ℝ) ∧
      L.starProjection (u 0).val ≠ 0 ∧
      ∃ x : ℝ → Fin 3 → Sphere 4, x 0 = u ∧ IsCausalAttentionSolution β Q K V x ∧
        ∀ i, Filter.Tendsto (fun t => (x t i).val) Filter.atTop
          (nhds (‖L.starProjection (u 0).val‖⁻¹ • L.starProjection (u 0).val))} := by
  haveI := full_support
  apply lt_of_lt_of_le (patch_open.measure_pos (law 4 3) patch_nonempty)
  apply measure_mono_ae
  filter_upwards [specialized β Q K] with u hu
  intro h
  obtain ⟨nz, ⟨x,h0,hx⟩, lim⟩ := hu
  exact ⟨patch_fails h, nz, x, h0, hx, lim x h0 hx⟩

end AttentionAudit.Example
#print axioms AttentionAudit.Example.specialized
#print axioms AttentionAudit.Example.positive_measure_without_half_space
