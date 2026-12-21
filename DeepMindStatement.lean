/-
Port of selected declarations from Google DeepMind's formal-papers-2024,
arxiv/2411.04990/Papers/arxiv_2411_04990/Defs.lean, revision 386f845dce130a8604f86e8df99303918c544a9f.
Uniform law from TauCetiProject/TauCeti, revision d91980bdc255e6e50506be147ad9bcb88eb9fcc0.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Apache License 2.0. See third_party/Apache-2.0.txt and third_party/README.md.
Adapted from N. Karagodin, Y. Polyanskiy, P. Rigollet, Clustering in Causal
Attention Masking, arXiv:2411.04990v2 (2024), CC BY 4.0, https://creativecommons.org/licenses/by/4.0/.
Changes: extracted definitions with Lean 4.24 imports and added a symmetric proposition.
No endorsement is implied. Provided without warranties.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open MeasureTheory Metric Real Set Topology
open scoped BigOperators InnerProductSpace Matrix
set_option autoImplicit false

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The uniform law on the unit sphere of a finite-dimensional real inner product space: the
surface measure `volume.toSphere` divided by its total mass. It is a probability measure in every
positive dimension; in dimension zero the sphere is empty. -/
def uniformSphereMeasure : Measure (sphere (0 : E) 1) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

end TauCeti.Probability

namespace Papers.arxiv_2411_04990

noncomputable def tangentProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : E :=
  y - (⟪x, y⟫_ℝ / ‖x‖ ^ 2) • x

noncomputable def matrixToCLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

noncomputable def causalAttentionZ {d n : ℕ} (β : ℝ)
    (Q K : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) : ℝ :=
  ∑ j ∈ Finset.Iic k, Real.exp (β * ⟪matrixToCLM Q (x k), matrixToCLM K (x j)⟫_ℝ)

noncomputable def causalAttentionField {d n : ℕ} (β : ℝ)
    (Q K V : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  tangentProj (x k)
    ((causalAttentionZ β Q K x k)⁻¹ •
      ∑ j ∈ Finset.Iic k, Real.exp (β * ⟪matrixToCLM Q (x k), matrixToCLM K (x j)⟫_ℝ) •
        matrixToCLM V (x j))

def IsCausalAttentionSolution {d n : ℕ} (β : ℝ) (Q K V : Matrix (Fin d) (Fin d) ℝ)
    (x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Prop :=
  ∀ (t : ℝ) (k : Fin n),
    HasDerivAt (fun s : ℝ ↦ (x s k : EuclideanSpace ℝ (Fin d)))
      (causalAttentionField β Q K V (fun i ↦ (x t i : EuclideanSpace ℝ (Fin d))) k) t

def ConjectureMultiTopEigenvalueClustering (d n : ℕ) : Prop :=
  2 ≤ d → ∀ (hn : 1 ≤ n),
  ∀ (β : ℝ) (Q K V : Matrix (Fin d) (Fin d) ℝ) (lamMax : ℝ)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
    0 < lamMax →
    2 ≤ Module.finrank ℝ L →
    (L = Module.End.eigenspace (matrixToCLM V : _ →ₗ[ℝ] _) lamMax) →
    (∀ z ∈ Lᗮ, matrixToCLM V z ∈ Lᗮ) →
    (∀ z ∈ Lᗮ, z ≠ 0 → ⟪matrixToCLM V z, z⟫_ℝ < lamMax * ‖z‖ ^ 2) →
    (∀ z : ℂ, Polynomial.aeval z (V.charpoly.map (algebraMap ℝ ℂ)) = 0 → z.re ≤ lamMax) →
    ∀ᵐ (x₀ : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      ∂Measure.pi (fun _ : Fin n ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))),
      ∀ (i₀ : Fin n), i₀ = ⟨0, hn⟩ →
      ∀ (y₁ : EuclideanSpace ℝ (Fin d)), y₁ = L.starProjection (x₀ i₀ : EuclideanSpace ℝ (Fin d)) →
      y₁ ≠ 0 →
      let ξ : EuclideanSpace ℝ (Fin d) := ‖y₁‖⁻¹ • y₁
      ∀ x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        x 0 = x₀ → IsCausalAttentionSolution β Q K V x →
        ∀ k : Fin n,
          Filter.Tendsto (fun t : ℝ ↦ (x t k : EuclideanSpace ℝ (Fin d))) Filter.atTop (𝓝 ξ)

/-- Same statement, restricted to symmetric value operators. -/
def SymmetricConjectureMultiTopEigenvalueClustering (d n : ℕ) : Prop :=
  2 ≤ d → ∀ (hn : 1 ≤ n),
  ∀ (β : ℝ) (Q K V : Matrix (Fin d) (Fin d) ℝ) (lamMax : ℝ)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
    (matrixToCLM V).toLinearMap.IsSymmetric →
    0 < lamMax →
    2 ≤ Module.finrank ℝ L →
    (L = Module.End.eigenspace (matrixToCLM V : _ →ₗ[ℝ] _) lamMax) →
    (∀ z ∈ Lᗮ, matrixToCLM V z ∈ Lᗮ) →
    (∀ z ∈ Lᗮ, z ≠ 0 → ⟪matrixToCLM V z, z⟫_ℝ < lamMax * ‖z‖ ^ 2) →
    (∀ z : ℂ, Polynomial.aeval z (V.charpoly.map (algebraMap ℝ ℂ)) = 0 → z.re ≤ lamMax) →
    ∀ᵐ (x₀ : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      ∂Measure.pi (fun _ : Fin n ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))),
      ∀ (i₀ : Fin n), i₀ = ⟨0, hn⟩ →
      ∀ (y₁ : EuclideanSpace ℝ (Fin d)), y₁ = L.starProjection (x₀ i₀ : EuclideanSpace ℝ (Fin d)) →
      y₁ ≠ 0 →
      let ξ : EuclideanSpace ℝ (Fin d) := ‖y₁‖⁻¹ • y₁
      ∀ x : ℝ → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        x 0 = x₀ → IsCausalAttentionSolution β Q K V x →
        ∀ k : Fin n,
          Filter.Tendsto (fun t : ℝ ↦ (x t k : EuclideanSpace ℝ (Fin d))) Filter.atTop (𝓝 ξ)

end Papers.arxiv_2411_04990
end
