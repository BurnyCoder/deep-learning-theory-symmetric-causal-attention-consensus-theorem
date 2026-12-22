import Specification
import DeepMindBridge
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! Derive the independent matrix statement, including the endpoint at zero. -/
noncomputable section
namespace AttentionAudit
open Filter MeasureTheory Metric Set Topology Papers.arxiv_2411_04990
open scoped InnerProductSpace Matrix ENNReal
set_option autoImplicit false
set_option maxHeartbeats 600000

-- The full type we expect the original theorem to have, including all
-- implicit binders. InspectModules compares expressions after kernel replay.
open CSA in
def CoreType : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : E →ₗ[ℝ] E} {l : ℝ} [MeasurableSpace E] [BorelSpace E],
    V.IsSymmetric → 0 < l →
    (∀ r : ℝ, Module.End.HasEigenvalue V r → r ≤ l) →
    2 ≤ Module.finrank ℝ (Module.End.eigenspace V l) →
    ∀ (β : ℝ) (Q K : E →ₗ[ℝ] E) (n : ℕ) (μ : Measure E) [μ.IsAddHaarMeasure],
      (∀ u : Fin (n+1) → Sph E, (∃ x, CSAFlow β Q K V u x) ∧
        ∀ x y, CSAFlow β Q K V u x → CSAFlow β Q K V u y → ∀ t ≥ 0, x t = y t) ∧
      ∀ᵐ u ∂Measure.pi (fun _ : Fin (n+1) => μ.toSphere),
        proj V l (u 0).val ≠ 0 ∧
        ∀ x, CSAFlow β Q K V u x → ∀ i,
          Tendsto (fun t => x t i) atTop (𝓝 (normalized (proj V l (u 0).val)))

theorem core_checked : CoreType := @CSA.symmetric_conjecture_two

variable {d n : ℕ}

theorem mass_one [NeZero d] : law d n univ = 1 := by
  let σ := (volume : Measure (Space d)).toSphere
  have hn : σ univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  have he : σ univ ≠ ⊤ := measure_ne_top _ _
  change Measure.pi (fun _ : Fin n => (σ univ)⁻¹ • σ) univ = 1
  simp only [Measure.pi_univ, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hn he,
    Finset.prod_const_one]

theorem positive_denominator (A : Mat d) (x : State d n) (i : Fin n) :
    0 < denominator A x i :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨i, Finset.mem_Iic.mpr le_rfl⟩

private theorem scale_law [NeZero d] :
    law d n = (((volume : Measure (Space d)).toSphere univ)⁻¹)^n •
        Measure.pi (fun _ : Fin n => (volume : Measure (Space d)).toSphere) := by
  let σ := (volume : Measure (Space d)).toSphere
  change Measure.pi (fun _ : Fin n => (σ univ)⁻¹ • σ) = _
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, σ]

private theorem id_query (z : Space d) : matrixToCLM (1 : Mat d) z = z := by
  change (1 : Mat d).toEuclideanLin z = z
  simp [Matrix.toEuclideanLin_apply]

private theorem agree (A V : Mat d) (x : State d (n+1)) (i : Fin (n+1)) (hi : ‖x i‖ = 1) :
    velocity A V x i = CSA.drift 1 (matrixToCLM 1).toLinearMap
      A.toEuclideanLin V.toEuclideanLin x i := by
  refine Eq.trans ?_ (causal_field_eq_drift 1 1 A V x i hi)
  unfold causalAttentionField tangentProj causalAttentionZ
  simp only [hi, one_pow, div_one, id_query, one_mul, Finset.smul_sum, smul_smul]
  simp only [velocity, pull, weight, denominator, div_eq_inv_mul]
  rfl

variable {A V : Mat d} {u : Fin (n+1) → Sphere d} {x : ℝ → State d (n+1)}

private theorem to_forward
    (hx : CSA.CSAFlow 1 (matrixToCLM 1).toLinearMap A.toEuclideanLin V.toEuclideanLin u x) :
    forward A V u x := by
  refine ⟨hx.init, fun t ht i => hx.unit i t ht, ?_⟩
  intro t ht i
  rw [agree _ _ _ _ (hx.unit i t ht)]
  exact (hx.ode i t ht).hasDerivWithinAt

-- A linear extension on t < 0 matches the prescribed right derivative at zero.
private theorem extend (hx : forward A V u x) :
    ∃ z, CSA.CSAFlow 1 (matrixToCLM 1).toLinearMap A.toEuclideanLin V.toEuclideanLin u z ∧
      ∀ t ≥ 0, z t = x t := by
  let w := velocity A V (x 0)
  let z := fun t : ℝ => if 0 ≤ t then x t else x 0 + t • w
  have h (t) (ht : 0 ≤ t) : z t = x t := if_pos ht
  refine ⟨z, ⟨?_, ?_, ?_⟩, h⟩
  · intro i
    rw [h 0 le_rfl, hx.1]
  · intro i t ht
    rw [h t ht, hx.2.1 t ht]
  · intro i t ht
    rw [h t ht, ← agree A V _ i (hx.2.1 t ht i)]
    have hr : HasDerivWithinAt (fun s => z s i) (velocity A V (x t) i) (Ici 0) t :=
      (hx.2.2 t ht i).congr (fun s hs => congrFun (h s hs) i) (congrFun (h t ht) i)
    rcases eq_or_lt_of_le ht with he|hp
    · subst t
      have hl : HasDerivAt (fun s : ℝ => x 0 i + s • w i) (w i) 0 := by
        simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (w i)).const_add (x 0 i))
      have left : HasDerivWithinAt (fun s => z s i) (w i) (Iic 0) 0 := by
        apply hl.hasDerivWithinAt.congr
        · intro s hs
          rcases eq_or_lt_of_le (mem_Iic.mp hs) with rfl|hs'
          · simp [z]
          · simp [z, not_le.mpr hs']
        · simp [z]
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using left.union hr
    · exact hr.hasDerivAt (Ici_mem_nhds hp)

theorem paper : Paper := by
  intro d n hd hn A V l hs hp hmax hm
  haveI : NeZero d := ⟨by omega⟩
  have hv : V.toEuclideanLin.IsSymmetric := Matrix.isHermitian_iff_isSymmetric.mp
    (show Vᴴ = V by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hs])
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨all, typical⟩ := CSA.symmetric_conjecture_two hv hp hmax hm 1
      (matrixToCLM 1).toLinearMap A.toEuclideanLin k volume
    refine ⟨mass_one, ?_, ?_⟩
    · intro u
      obtain ⟨x,hx⟩ := (all u).1
      refine ⟨⟨x, to_forward hx⟩, ?_⟩
      intro y z hy hz t ht
      obtain ⟨Y,hY,ey⟩ := extend hy
      obtain ⟨Z,hZ,ez⟩ := extend hz
      exact (ey t ht).symm.trans (((all u).2 Y Z hY hZ t ht).trans (ez t ht))
    · rw [scale_law]
      apply Measure.ae_smul_measure
      filter_upwards [typical] with u hu
      refine ⟨hu.1, ?_⟩
      intro x hx i
      obtain ⟨X,hX,eq⟩ := extend hx
      exact (hu.2 X hX i).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => congrFun (eq t ht) i)

end AttentionAudit
#print axioms AttentionAudit.paper
