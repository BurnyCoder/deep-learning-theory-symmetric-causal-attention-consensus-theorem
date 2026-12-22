import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi

/-!
Independent statement of the manuscript's equation (1) and Theorem 1.
This file imports only Mathlib. It can be read and elaborated before loading
the proposed proof. The score is a single arbitrary matrix. At time zero
a right derivative suffices. No behavior at negative times is prescribed.
-/

noncomputable section
namespace AttentionAudit
open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix
set_option autoImplicit false

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Sphere (d : ℕ) := ↥(sphere (0 : Space d) 1)
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
abbrev State (d n : ℕ) := Fin n → Space d

variable {d n : ℕ}

def law (d n : ℕ) : Measure (Fin n → Sphere d) :=
  let σ := (volume : Measure (Space d)).toSphere
  Measure.pi (fun _ : Fin n => (σ univ)⁻¹ • σ)

def weight (A : Mat d) (x : State d n) (i j : Fin n) : ℝ :=
  Real.exp ⟪x i, A.toEuclideanLin (x j)⟫_ℝ

def denominator (A : Mat d) (x : State d n) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.Iic i, weight A x i j

def pull (A V : Mat d) (x : State d n) (i : Fin n) : Space d :=
  ∑ j ∈ Finset.Iic i, (weight A x i j / denominator A x i) • V.toEuclideanLin (x j)

def velocity (A V : Mat d) (x : State d n) (i : Fin n) : Space d :=
  pull A V x i - ⟪x i, pull A V x i⟫_ℝ • x i

def forward (A V : Mat d) (u : Fin n → Sphere d) (x : ℝ → State d n) : Prop :=
  (∀ i, x 0 i = (u i).val) ∧
  (∀ t ≥ 0, ∀ i, ‖x t i‖ = 1) ∧
  ∀ t ≥ 0, ∀ i, HasDerivWithinAt (fun s => x s i) (velocity A V (x t) i) (Ici 0) t

def Paper : Prop :=
  ∀ (d n : ℕ) (_hd : 2 ≤ d) (hn : 1 ≤ n) (A V : Mat d) (l : ℝ),
    Vᵀ = V → 0 < l →
    (∀ r : ℝ, Module.End.HasEigenvalue V.toEuclideanLin r → r ≤ l) →
    2 ≤ Module.finrank ℝ (Module.End.eigenspace V.toEuclideanLin l) →
    law d n univ = 1 ∧
    (∀ u : Fin n → Sphere d, (∃ x, forward A V u x) ∧
      ∀ x y, forward A V u x → forward A V u y → ∀ t ≥ 0, x t = y t) ∧
    ∀ᵐ u : Fin n → Sphere d ∂law d n,
      let y := (Module.End.eigenspace V.toEuclideanLin l).starProjection (u ⟨0, hn⟩).val
      y ≠ 0 ∧ ∀ x, forward A V u x → ∀ i,
        Tendsto (fun t => x t i) atTop (𝓝 (‖y‖⁻¹ • y))

end AttentionAudit
