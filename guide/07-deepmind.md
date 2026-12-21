[All chapters](README.md) · [Previous](06-consensus.md) · [Next](08-dimension.md) · [Printable guide](consensus-guide.pdf)

# Matching the Google DeepMind statement

## What we are comparing

**Sources** · [DeepMind, Defs.lean](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/Papers/arxiv_2411_04990/Defs.lean#L691-L711) · [Tau Ceti, uniform law](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Probability/Distributions/Uniform/Sphere/Basic.lean#L72-L80) · [upstream toolchain](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/lean-toolchain) · [local toolchain](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/lean-toolchain) · [comparison script](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/third_party/check_statement.py)

A **conjecture** is a proposed mathematical statement. Writing it as a Lean `Prop` gives the claim a precise meaning. Proving that proposition requires a separate declaration. Google DeepMind's [formalization of Conjecture 2](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/Papers/arxiv_2411_04990/Defs.lean#L685-L711) supplies the proposition. This project proves its restriction to symmetric value operators.

The upstream project uses Lean 4.36.0. This proof uses 4.24.0. The comparison uses a local copy of the precise declarations needed here, compiled under 4.24.0. We compare the source text with the pinned revisions. This checks the selected source declarations across versions. The proof uses the local versions of the imported libraries. The original paper uses a perpendicular-space subscript in its projection formula. DeepMind's [explanation, item 9](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/README.md#L85-L86) chooses projection onto $L$, as do we.

The law of a random point is the measure assigning each event its probability. The **uniform law** divides surface area by total area. `univ` denotes the whole space and `volume` ordinary volume. `Metric.sphere 0 1` is the collection of points at distance one from zero. The expression `matrixToCLM` turns a matrix into a continuous linear map. `Finset.Iic k` collects all indices less than or equal to $k$. DeepMind's tangent projection divides by squared length to allow general nonzero vectors.

**Sources** · [Original model and projection convention](https://arxiv.org/pdf/2411.04990#page=5) · [Selected definitions with parameters](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/third_party/README.md) · [Zero excluded in the strict inequality](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/Papers/arxiv_2411_04990/Defs.lean#L691-L704)

To derive the general tangent projection, let $x\ne0$ and let $y$ be the proposed velocity. Find a number $a$ for which $y-ax$ is perpendicular to $x$.

$$
\begin{aligned}
 0&=\langle x,y-ax\rangle=\langle x,y\rangle-a\langle x,x\rangle
   =\langle x,y\rangle-a\|x\|^2,\\
 a\|x\|^2&=\langle x,y\rangle,\qquad
 a=\frac{\langle x,y\rangle}{\|x\|^2},\\
 \operatorname{tangentProj}(x,y)&=y-\frac{\langle x,y\rangle}{\|x\|^2}x .
\end{aligned}
$$

The positivity of $\|x\|^2$ justifies division. A point on a unit sphere always satisfies it. A matrix on $d$ coordinates is a function of two indices. `Matrix (Fin d) (Fin d)` gives those two index types. A **sphere-valued path** returns both a vector and a proof that this vector has unit length. The derivative in the definition below is taken after extracting that vector. A parameter in braces is inferred from context, including which $d$ and $n$ are involved.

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

## Reading the spectral and probability hypotheses

**Sources** · [Upstream proposition](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/Papers/arxiv_2411_04990/Defs.lean#L691-L711) · [Symmetric restriction](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/DeepMindStatement.lean#L89-L110) · [Axler, chapters 5 and 9](https://linear.axler.net/) · [Characteristic roots and spectrum](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/LinearAlgebra/Matrix/Charpoly/Eigs.lean#L72)

Here $\mathbb N$ denotes the nonnegative integers. The variables $d,n$ count coordinates and tokens. The premise $2\le d$ permits a leading space of dimension at least two. The premise $1\le n$ makes the first index meaningful. A **complex number** is a pair of real numbers written $a+bi$ with $i^2=-1$. The number $a$ is its real part. We need these numbers to read one hypothesis of DeepMind's original statement, even though the argument on symmetric matrices only compares real eigenvalues.

A **determinant** assigns a number to a square matrix. One definition is the unique rule linear in each column separately that vanishes when two columns coincide and gives one on the identity matrix. Swapping two columns changes its sign. For two columns $(a,c)$ and $(b,d)$ the formula is $ad-bc$. A basic theorem of linear algebra says the determinant vanishes exactly when the columns are linearly dependent. In that case there are coefficients, not all zero, whose weighted sum of columns is zero. Putting these coefficients into a vector $v$ gives precisely a nonzero solution of the matrix equation with right side zero.

A **submodule** over the reals is a vector subspace. The symbol $L^\perp$ denotes vectors perpendicular to all of $L$. Invariance of this complement means $Vz\in L^\perp$ whenever $z\in L^\perp$. The **strict bound** says $\langle Vz,z\rangle<\lambda\|z\|^2$ for nonzero such vectors. The restriction to $z\ne0$ matters. At $z=0$ the printed strict comparison in Conjecture 2 would read $0<0$. The Lean statement explicitly excludes zero. For a polynomial $p$, a **root** is a number $s$ for which $p(s)=0$. The **characteristic polynomial** is the determinant of $sI-V$ as a function of $s$. The determinant measures signed volume scaling and is zero precisely when a square map collapses some nonzero direction. Thus roots of this polynomial are eigenvalues, allowing complex coordinates. The complex-root premise bounds those real parts by $\lambda$. In Lean `charpoly.map` converts coefficients to complex numbers, `aeval` evaluates the polynomial and `z.re` takes the real part.

Using the determinant property gives a chain of equivalences over the complex numbers,

$$
\begin{aligned}
 \det(sI-V)=0
 &\ \Longleftrightarrow\ (sI-V)v=0\text{ for some }v\ne0\\
 &\ \Longleftrightarrow\ sv-Vv=0\text{ for some }v\ne0\\
 &\ \Longleftrightarrow\ Vv=sv\text{ for some }v\ne0 .
\end{aligned}
$$

Each double arrow means both directions hold. For a diagonal example $V=\operatorname{diag}(2,2,-1)$, the matrix $sI-V$ has entries $s-2,s-2,s+1$ on the diagonal. By linearity in the columns its determinant is $(s-2)(s-2)(s+1)$ times the determinant of the identity, hence $(s-2)^2(s+1)$. The roots are $2$ and $-1$. Their real parts are at most $2$. On the complementary third axis $z=(0,0,t)$ with $t\ne0$ we also have $\langle Vz,z\rangle=-t^2<2t^2=2\|z\|^2$.

The order of the logical requirements is important. First fix $d,n$ and the matrices. Then impose the spectral conditions. Under their product of uniform laws, almost every initial list must have the following property. For every choice of first index equal to zero and every supplied projected vector equal to the true projection, if that vector is nonzero then **every** solution from that start has the stated limit in **every** position. The exceptional set is chosen before the solution is supplied. Lean's `let` introduces a local abbreviation, so the line naming $\xi$ adds no hypothesis.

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

For instance the current index $k=2$ in a list of length four can see $0,1,2$ and cannot see $3$. Its earlier-index type is `Fin 2`. Splitting the sum gives
$f(0)+f(1)+f(2)=f(2)+(f(0)+f(1))$.
The symbols $f(0),f(1),f(2)$ may be numbers or vectors. The equality uses only the rules for adding and rearranging finitely many terms. Here is why the argument is valid in arbitrary length. A Lean finite index stores an integer together with a proof that it is below the bound. Two indices with the same integer are equal. The forward map changes only the proof of the bound, using $j<k<n+1$ to get $j<n+1$. The inverse starts from an earlier index and uses its proof of $j<k$. Composing these maps in either order preserves the integer and hence the index.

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

**Sources** · [Equality of velocities and path conversion](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/DeepMindBridge.lean#L34-L57) · [Original row velocity](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2987-L3002) · [Definition used upstream](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/Papers/arxiv_2411_04990/Defs.lean#L248-L273)

Writing $h_k$ for the common pull and using $\|x_k\|=1$ gives

$$
\begin{aligned}
 \operatorname{tangentProj}(x_k,h_k)
 &=h_k-\frac{\langle x_k,h_k\rangle}{\|x_k\|^2}x_k\\
 &=h_k-\frac{\langle x_k,h_k\rangle}{1^2}x_k
   =h_k-\langle x_k,h_k\rangle x_k .
\end{aligned}
$$

This proves equality of the two velocities at the states where it is used. At time zero forgetting the sphere proof returns exactly the initial vector. At each time the sphere proof gives unit length. At every nonnegative time the upstream derivative hypothesis is available because it holds at every real time, including zero. Replace its velocity using the equality above. These are precisely the three fields of `CSAFlow`. The argument requires only this direction of implication.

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

**Sources** · [Exact bound proved in the bridge](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/DeepMindBridge.lean#L58-L75) · [General theorem and its hypotheses](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L3133-L3144)

Subtracting $r\langle u,v\rangle$ from both sides produces

$$
 \lambda\langle u,v\rangle-r\langle u,v\rangle
   =r\langle u,v\rangle-r\langle u,v\rangle=0 .
$$

Factor the left side and divide by $\lambda-r$, which is nonzero because $r>\lambda$. This proves $\langle u,v\rangle=0$ for every $u\in L$. At the last step one need not even divide by $\|v\|^2$. Multiplying $\lambda\le r$ by the nonnegative $\|v\|^2$ gives $\lambda\|v\|^2\le r\|v\|^2$, contradicting $r\|v\|^2<\lambda\|v\|^2$. The vector is nonzero because eigenvectors are required to be nonzero. That requirement is indispensable to invoke the strict inequality.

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

**Sources** · [Surface mass in positive dimension](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L57-L86) · [Product on rectangles](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Constructions/Pi.lean#L275-L290) · [Proof of the normalization factor](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/DeepMindBridge.lean#L76-L87)

In dimension $d\ge2$ the sphere measure has finite positive total mass. Its cone formula on all directions gives $d$ times the volume of the open unit ball, a positive finite number. Thus $c$ is finite and positive. For example, with three factors,

$$
\begin{aligned}
  (c\sigma(B_1))(c\sigma(B_2))(c\sigma(B_3))
  &=c\,c\,c\,\sigma(B_1)\sigma(B_2)\sigma(B_3)\\
  &=c^3\sigma(B_1)\sigma(B_2)\sigma(B_3).
\end{aligned}
$$

For $N$ factors the same regrouping yields $c^N$. Both finite measures therefore agree on all measurable rectangles, which determines the product measure. This proves equality of measures, so we may apply the scalar null-event rule even though the event concerns trajectories rather than independent conditions on individual tokens.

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

**Sources** · [The symmetric statement](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/DeepMindStatement.lean#L89-L110) · [Final specialization](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/DeepMindBridge.lean#L90-L115) · [Verification record](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/verification.txt)

Here is how the last proof commands correspond to these steps. `cases n` separates zero from the successor of a number $k$. The zero case would require $1\le0$. In the successor case the core theorem expects the parameter $k$ because its list type already adds one. The dimension bound $2\le d$ rules out $d=0$ and supplies the instance `NeZero d` needed for the sphere law. After `subst L` the variable $L$ everywhere denotes the eigenspace. The suffix `.2` takes the almost-everywhere conclusion of the main theorem. Among the spectral hypotheses the two premise names beginning `_h` mark assumptions that remain in scope but are unused. The later premise named `_hy` is also unnecessary because the main theorem gives the limit and nonvanishing together.

The measure calculation lets `filter_upwards` fix one start satisfying that conclusion. Substituting $i_0$ and $y_1$ leaves the normalized projection with no extra choice. If the supplied start is $x_0$ and $x(0)=x_0$, the conversion lemma first produces a flow from $x(0)$. Rewriting the equality makes it a flow from $x_0$. The limit clause now applies to that very path and the arbitrary requested index $j$. This completes the proof with the original order of quantifiers.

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

**Scope.** The alignment is a source comparison of seven upstream definitions plus a kernel-checked proof of the restricted proposition in the project's toolchain. The unrestricted proposition is recorded for comparison. Its nonsymmetric instances are outside this proof. The paper's separate dimension, spacing and periodic-spectrum arguments also lie outside this formalization.

---

[All chapters](README.md) · [Previous](06-consensus.md) · [Next](08-dimension.md) · [Printable guide](consensus-guide.pdf)
