[All chapters](README.md) · [Previous](06-consensus.md) · [Printable guide](consensus-guide.pdf)

# Matching the Google DeepMind statement

## What we are comparing

**Sources** · [DeepMind, Defs.lean](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/Papers/arxiv_2411_04990/Defs.lean#L691-L711) · [Tau Ceti, uniform law](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Probability/Distributions/Uniform/Sphere/Basic.lean#L72-L80) · [upstream toolchain](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/lean-toolchain) · [local toolchain](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/lean-toolchain) · [comparison script](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/third_party/check_statement.py)

A **conjecture** is a proposed mathematical statement. Writing it as a Lean `Prop` gives the claim a precise meaning. Proving that proposition requires a separate declaration. Google DeepMind's [formalization of Conjecture 2](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/Papers/arxiv_2411_04990/Defs.lean#L685-L711) supplies the proposition. This project proves its restriction to symmetric value operators.

The upstream project uses Lean 4.36.0. This proof uses 4.24.0. The comparison uses a local copy of the precise declarations needed here, compiled under 4.24.0. We compare the source text with the pinned revisions. This checks the selected source declarations across versions. The proof uses the local versions of the imported libraries. The original paper's prose and projection subscript can be read differently. DeepMind's [explanation, item 9](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/README.md) chooses projection onto $L$, as do we.

The law of a random point is the measure assigning each event its probability. The **uniform law** divides surface area by total area. `univ` denotes the whole space and `volume` ordinary volume. `Metric.sphere 0 1` is the collection of points at distance one from zero. The expression `matrixToCLM` turns a matrix into a continuous linear map. `Finset.Iic k` collects all indices less than or equal to $k$. DeepMind's tangent projection divides by squared length to allow general nonzero vectors.

<details>
<summary>Lean 4 · The uniform law, matrices, causal sum, field and solution · DeepMindStatement.lean 1–64</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/DeepMindStatement.lean#L1-L64)

```lean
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
```

</details>

A **submodule** over the reals is a vector subspace. The symbol $L^\perp$ denotes vectors perpendicular to all of $L$. Invariance of this complement means $Vz\in L^\perp$ whenever $z\in L^\perp$. The **strict bound** says $\langle Vz,z\rangle<\lambda\|z\|^2$ for nonzero such vectors. The **characteristic polynomial** is the determinant of $sI-V$ as a function of $s$. The determinant measures signed volume scaling and is zero precisely when a square map collapses some nonzero direction. Thus roots of this polynomial are eigenvalues, allowing complex coordinates. A complex number is $a+bi$ with $i^2=-1$ and real part $a$. The complex-root premise bounds those real parts by $\lambda$. In Lean `charpoly.map` converts coefficients to complex numbers, `aeval` evaluates the polynomial and `z.re` takes the real part.

Read the two definitions below in order. With the new name, the only inserted premise is `(matrixToCLM V).toLinearMap.IsSymmetric`. It belongs inside the quantifiers over matrices. Adding symmetry outside the scope of the quantified $V$ could give an unrelated statement.

<details>
<summary>Lean 4 · The original proposition and exactly one added hypothesis · DeepMindStatement.lean 65–113</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/DeepMindStatement.lean#L65-L113)

```lean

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
```

</details>

## Reindexing the sum and comparing the velocities

**Sources** · [inclusive interval splitting](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Order/Interval/Finset/Basic.lean#L781) · [reindexing a sum](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean#L433)

Take a positive number of tokens and write it as $n+1$. The Lean indices run from $0$ to $n$. For a given index $k$, the inclusive sum can be split as

$$
 \sum_{j\le k} f(j)=f(k)+\sum_{j<k}f(j)
 =f(k)+\sum_{j\,\in\,\mathrm{Fin}(k.\mathrm{val})}
 f(\operatorname{before}(k,j)).
$$

The map `before` retains the same integer. Its value lies below $k$ because the input does. Equal outputs force equal input integers and hence equal indices. Each earlier index is obtained by taking its integer with the proof that it is below $k$. This supplies the full bijection in `inclusive_sum`. The empty earlier sum at $k=0$ gives zero.

<details>
<summary>Lean 4 · Splitting the inclusive sum by a bijection · DeepMindBridge.lean 1–33</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/DeepMindBridge.lean#L1-L33)

```lean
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

```

</details>

Put $w_j=\exp(\beta\langle Qx_k,Kx_j\rangle)$ and $D=\sum_{j\le k}w_j$. The same identity works for both the scalar denominator and vector numerator. Distribute the reciprocal over the sum.

$$
\begin{aligned}
 D^{-1}\sum_{j\le k}w_j Vx_j
 &=D^{-1}\left(w_kVx_k+\sum_{j<k}w_jVx_j\right)\\
 &=(D^{-1}w_k)Vx_k+\sum_{j<k}(D^{-1}w_j)Vx_j\\
 &=\frac{w_k}{D} Vx_k+\sum_{j<k}\frac{w_j}{D}Vx_j=h_k.
\end{aligned}
$$

The projected pull is $h_k-(\langle x_k,h_k\rangle/\|x_k\|^2)x_k=h_k-(\langle x_k,h_k\rangle/1)x_k=h_k-\langle x_k,h_k\rangle x_k$. This proves equality of the two velocities on the sphere. The all-real-time hypothesis supplies the equation at each $t\ge0$. Taking the underlying vector of every sphere point preserves its derivative and supplies unit norm. The initial state is its value at zero. This is the implication we need, with no reverse implication about negative times required.

<details>
<summary>Lean 4 · Equality on the sphere and conversion of paths · DeepMindBridge.lean 34–57</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/DeepMindBridge.lean#L34-L57)

```lean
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

```

</details>

## Turning the spectral assumptions into the required bound

**Sources** · [eigenvalues and eigenvectors](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/LinearAlgebra/Eigenspace/Basic.lean#L411) · [Axler, ch. 7](https://linear.axler.net/)

Suppose an eigenvalue $r>\lambda$ has eigenvector $v\ne0$. For every $u\in L$,

$$
 \lambda\langle u,v\rangle
 =\langle\lambda u,v\rangle=\langle Vu,v\rangle
 =\langle u,Vv\rangle=\langle u,rv\rangle=r\langle u,v\rangle.
$$

Subtracting gives $(\lambda-r)\langle u,v\rangle=0$. Since $\lambda-r\ne0$, $v$ is perpendicular to all of $L$. The strict bound then gives

$$
 r\|v\|^2=r\langle v,v\rangle
 =\langle rv,v\rangle=\langle Vv,v\rangle<\lambda\|v\|^2 .
$$

But $r>\lambda$ and $\|v\|^2>0$. This contradiction proves `hmax`. DeepMind's complement-invariance and complex-root premises remain in the statement. This argument obtains the needed upper bound using symmetry and the strict bound alone.

<details>
<summary>Lean 4 · The upper bound from orthogonality · DeepMindBridge.lean 58–75</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/DeepMindBridge.lean#L58-L75)

```lean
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

```

</details>

## Transferring the event and specializing the conclusion

**Sources** · [measures of rectangles and uniqueness](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Constructions/Pi.lean#L275) · [scaling an almost-everywhere event](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/MeasureSpace.lean#L928)

Let $\sigma$ be surface area and $c=1/\sigma(\text{whole sphere})$. Each probability is $c$ times area. On a product of $N$ sets $B_i$ this gives
$\prod_i(c\sigma(B_i))=(\prod_i c)(\prod_i\sigma(B_i))=c^N\prod_i\sigma(B_i)$. Thus the product of the uniform laws is precisely $c^N$ times the product of the area measures. In particular any area-product null event has probability $c^N\cdot0=0$.

<details>
<summary>Lean 4 · Product of normalized surface measures · DeepMindBridge.lean 76–87</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/DeepMindBridge.lean#L76-L87)

```lean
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

```

</details>

Zero tokens contradict the positive-length premise. For $n+1$ tokens, substitute the given eigenspace for $L$ and use the upper bound just proved. Take the second conclusion of `CSA.symmetric_conjecture_two` with ordinary volume. Transfer it to the normalized product. For an input in this event substitute the given first index $i_0=0$ and $y_1=Px_0(0)$. The local theorem already ensures nonvanishing almost surely. DeepMind instead asks for the limit conditional on $y_1\ne0$. Convert the supplied path by `to_csa_flow` and substitute its prescribed start. Its limit is exactly $\|y_1\|^{-1}y_1$ at every index. This is `symmetric_multi_top`.

<details>
<summary>Lean 4 · The checked symmetric specialization · DeepMindBridge.lean 88–115</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/DeepMindBridge.lean#L88-L115)

```lean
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
```

</details>

**How to audit the match.** Three checks address different questions.

1. Compare the original `ConjectureMultiTopEigenvalueClustering` with [the pinned upstream lines](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/Papers/arxiv_2411_04990/Defs.lean#L691-L711). The source check also compares the five definitions that specify the equation and the definition giving the probability law.
2. Compare the [restricted proposition](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/DeepMindStatement.lean#L89-L110) with that local copy. Look for the name change and the single symmetry hypothesis. In particular, the quantifier over solutions is still universal.
3. Inspect the [verification record](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/verification.txt). Lean checks the proof of that restricted proposition. Merely declaring a proposition, even one whose text agrees exactly with its source, would leave the proof obligation untouched.

**Scope.** The alignment is a source comparison of seven upstream definitions plus a kernel-checked implication in the project's toolchain. The unrestricted proposition is recorded for comparison. Its nonsymmetric instances are outside this proof. The paper's separate dimension, spacing and periodic-spectrum arguments also lie outside this formalization.

---

[All chapters](README.md) · [Previous](06-consensus.md) · [Printable guide](consensus-guide.pdf)
