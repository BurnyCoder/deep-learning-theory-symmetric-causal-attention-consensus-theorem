[All chapters](README.md) · [Previous](01-start.md) · [Next](03-rows.md) · [Printable guide](consensus-guide.pdf)

# Choosing coordinates and constructing the motion

## Why a second leading coordinate must exist

**Sources** · [Axler, chs. 6–7](https://linear.axler.net/) · [ordered eigenbasis](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/InnerProductSpace/Spectrum.lean#L238) · [dimension under an injection](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/LinearAlgebra/Dimension/StrongRankCondition.lean#L496)

An **eigenbasis** is a basis made of eigenvectors. Because $V$ is symmetric, the spectral theorem in Chapter 1 lets us choose these eigenvectors to be orthonormal. Start with the one having the largest eigenvalue. An **axis** is the line of multiples of one basis vector. The number of dimensions in the proof is finite, so “largest,” written $\max$, and “smallest,” written $\min$, always select entries of a nonempty finite list. For example $\max(1,3)=3$ and $\min(1,3)=1$. Lean uses `Fintype` for a type with a finite collection of elements. A type of earlier positions may be empty in the first row.

The first coordinate in an eigenbasis is one direction, and the leading eigenspace can contain many. Write $e=(1,0,\ldots,0)$ for the first coordinate vector. Denote a point by $x=(u,z)$ with first coordinate $u$ and remaining coordinates $z_a$. Lean uses a finite index type `ι` for $a$, and `κ` for the earlier positions of the current token. The pair `Pt ι` carries the **maximum norm** $\max(|u|,\max_a|z_a|)$ for estimates. For the empty list of remaining coordinates the inner maximum in this norm is taken as zero. The sphere condition still uses $u^2+\sum_a z_a^2=1$. Each square is at most the sum, so each absolute coordinate is at most one. For $d$ coordinates, the maximum norm is at most the Euclidean norm and the latter is at most $\sqrt d$ times the maximum, by summing $d$ squares each bounded by the largest square. They give the same limits.

**Sources** · [Coordinates in a finite product](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Topology/Constructions.lean#L695) · [Bounds on unit vectors](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L909-L920)

To keep the two lengths distinct, use $\|x\|_2$ for the Euclidean length coming from the dot product, and $\|x\|_\infty$ for the largest absolute coordinate. Let $M=\|x\|_\infty$. Choose $j$ with $|x_j|=M$. Then

$$
 M^2=x_j^2\le\sum_{a=1}^d x_a^2
 \le\sum_{a=1}^d M^2=d M^2,
 \quad M\le\|x\|_2\le\sqrt d\,M.
$$

Apply these inequalities to the difference between two vectors. A Euclidean error below $\varepsilon$ gives a maximum error below $\varepsilon$. A maximum error below $\varepsilon/\sqrt d$ gives a Euclidean error below $\sqrt d\,\varepsilon/\sqrt d=\varepsilon$. For example $(3/5,4/5)$ has length $\sqrt{9/25+16/25}=1$ but maximum norm $4/5$. In the estimates below, the norm on a pair or list of coordinate objects is the maximum of their norms unless explicitly marked as Euclidean.

<details>
<summary>Lean 4 · Points, prefixes and bounds · SymmetricConjecture2.lean 894–921</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L894-L921)

```lean
/-! ## 6. Diagonal value operator, softmax weights and projective coordinates -/

noncomputable section
open Filter Topology Set Real
namespace CSA
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped ContDiff
variable {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev Pt (ι : Type) := ℝ × (ι → ℝ)
abbrev Data (ι κ : Type) := (κ → Pt ι) × Pt ι
abbrev Chart (ι κ : Type) := (κ → Pt ι) × (ι → ℝ)
def pole : Pt ι := (1,0)
def north : κ → Pt ι := fun _ => pole
def UnitPt (x : Pt ι) := x.1 ^ 2 + ∑ i, (x.2 i)^2 = 1
theorem UnitPt.fst {x : Pt ι} (h : UnitPt x) : |x.1| ≤ 1 := by
  unfold UnitPt at h
  exact abs_le.mpr (by constructor <;> nlinarith
    [show 0 ≤ ∑ i, (x.2 i)^2 by positivity])
theorem UnitPt.snd {x : Pt ι} (h : UnitPt x) (i : ι) : |x.2 i| ≤ 1 := by
  unfold UnitPt at h
  have H := Finset.single_le_sum (f := fun i => x.2 i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_le.mpr (by constructor <;> nlinarith [sq_nonneg x.1])
theorem UnitPt.norm {x : Pt ι} (h : UnitPt x) : ‖x‖ ≤ 1 := by
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, pi_norm_le_iff_of_nonneg zero_le_one]
  exact ⟨h.fst, fun i => by simpa using h.snd i⟩

```

</details>

A **bijection** pairs each input with a different output and reaches every output. Applying the reverse pairing undoes the original function. A coordinate change $R$ writes a vector in an orthonormal eigenbasis and separates the first coordinate. Its inverse, denoted $R^{-1}$, reconstructs the vector. The notation `≃L[ℝ]` means a continuous real linear bijection with continuous inverse. Orthonormality gives $\langle \sum_a x_a e_a,\sum_b y_b e_b\rangle=\sum_{a,b}x_ay_b\langle e_a,e_b\rangle=\sum_a x_a y_a$. This sum separates into first and remaining terms. This is the function `ip`. Distributing the sum gives its linearity. If its value on $(x,x)$ vanishes, every nonnegative square vanishes, so $x=0$.

Write $e_a$ for the $a$th basis vector. The reason the double sum collapses is that $\langle e_a,e_b\rangle$ equals zero for $a\ne b$ and one for $a=b$. For each fixed $a$,

$$
 \sum_b x_a y_b\langle e_a,e_b\rangle
 = x_a y_a\cdot1 +\sum_{b\ne a}x_a y_b\cdot0=x_a y_a .
$$

In split coordinates this gives $\operatorname{ip}((u,z),(v,w))=uv+\sum_a z_aw_a$. A linear map taking one vector to its list of coordinates has inverse $(c_a)_a\mapsto\sum_a c_ae_a$. In particular the $j$th coordinate of $x$ is $\langle e_j,x\rangle=\sum_a c_a\langle e_j,e_a\rangle=c_j$.

<details>
<summary>Lean 4 · Euclidean inner product inside the coordinate type · SymmetricConjecture2.lean 2037–2075</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2037-L2075)

```lean
/-! ## 17. Householder reflection within the leading eigenspace -/

noncomputable section
open Filter Topology Set Real
namespace CSA
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped ContDiff
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {N : Net ι} {y : ℝ → κ → Pt ι} {x : ℝ → Pt ι}
open MeasureTheory
open scoped Pointwise NNReal

def ip (a b : Pt ι) : ℝ := a.1*b.1 + ∑ i, a.2 i * b.2 i
theorem ip_sym (a b : Pt ι) : ip a b = ip b a := by
  simp only [ip,mul_comm b.1 a.1, mul_comm (b.2 _) (a.2 _)]
theorem ip_sub (x y z : Pt ι) : ip (x-y) z = ip x z - ip y z := by
  simp [ip,sub_mul,Finset.sum_sub_distrib]; ring
theorem ip_sub' (x y z : Pt ι) : ip x (y-z) = ip x y - ip x z := by
  rw [ip_sym,ip_sub,ip_sym y,ip_sym z]
theorem ip_smul (a : ℝ) (x y : Pt ι) : ip (a • x) y = a * ip x y := by
  simp [ip,mul_assoc,Finset.mul_sum,mul_add]
theorem ip_smul' (a : ℝ) (x y : Pt ι) : ip x (a • y) = a * ip x y := by
  rw [ip_sym,ip_smul,ip_sym y]
theorem ip_self (x : Pt ι) : ip x x = x.1^2 + ∑ i, (x.2 i)^2 := by simp [ip,sq]
theorem ip_pos {x : Pt ι} (h : x ≠ 0) : 0 < ip x x := by
  rw [ip_self]
  by_contra! hn
  apply h
  have P : 0 ≤ ∑ i,(x.2 i)^2 := by positivity
  ext i
  · change x.1 = 0; nlinarith
  · change x.2 i = 0
    nlinarith [Finset.single_le_sum (f := fun i => x.2 i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i),sq_nonneg x.1]
@[fun_prop] theorem ip_cont : Continuous (fun p : Pt ι × Pt ι => ip p.1 p.2) := by
  unfold ip; fun_prop

```

</details>

In `splitVec` Lean separates the first index. In the file the total dimension here is written as `d+1`, so the remaining indices have type `Fin d`. On a triple, splitting sends $(x_0,x_1,x_2)$ to $(x_0,(x_1,x_2))$ and `Fin.cons` puts $x_0$ back in front. Both orders of doing and undoing the split give back all coordinates. This proves both inverse identities.

<details>
<summary>Lean 4 · Separating one axis in an eigenbasis · SymmetricConjecture2.lean 2855–2895</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2855-L2895)

```lean
/-! ## 24. The spectral theorem and orthogonal projection -/

noncomputable section
open Filter Topology Set Real
namespace CSA
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped ContDiff
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {N : Net ι} {y : ℝ → κ → Pt ι} {x : ℝ → Pt ι}
open MeasureTheory
open scoped Pointwise NNReal
variable {n : ℕ} {X : ℝ → Config ι n}
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : E →ₗ[ℝ] E} {d : ℕ}

def splitVec (d : ℕ) : (Fin (d+1) → ℝ) ≃L[ℝ] Pt (Fin d) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => (x 0,fun j => x j.succ)
    invFun := fun z => Fin.cons (α := fun _ => ℝ) z.1 z.2
    left_inv := by
      intro x
      funext i
      cases i using Fin.cases <;> simp
    right_inv := by intro z; ext i <;> simp
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def basis (h : V.IsSymmetric) (hd : Module.finrank ℝ E = d+1) : E ≃L[ℝ] Pt (Fin d) :=
  ((h.eigenvectorBasis hd).repr.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d+1) => ℝ))).trans (splitVec d)

theorem basis_ip (h : V.IsSymmetric) (hd : Module.finrank ℝ E = d+1) (x y : E) :
    ip (basis h hd x) (basis h hd y) = ⟪x,y⟫_ℝ := by
  let e := (h.eigenvectorBasis hd).repr
  rw [← e.inner_map_map x y,PiLp.inner_apply,Fin.sum_univ_succ]
  change e x 0 * e y 0 + (∑ i : Fin d, e x i.succ * e y i.succ) = _
  simp [mul_comm]

```

</details>

Mathlib lists the eigenvalues of a symmetric operator in nonincreasing order, allowing repetitions. Write $\lambda$ for the assumed upper bound with an eigenspace of dimension at least two. Suppose no coordinate after the first had eigenvalue $\lambda$. For any $x$ in this eigenspace, comparison of the two ways of computing $R(Vx)$ gives, at coordinate $a$ after the first,

$$
 \lambda z_a=\mu_a z_a,\qquad
 0=\mu_a z_a-\lambda z_a=(\mu_a-\lambda)z_a .
$$

Since $\mu_a-\lambda\ne0$, every such $z_a=0$. The first coordinate alone would distinguish all vectors in this eigenspace. This is an **injection**, a map with different outputs for different inputs. A list is **linearly independent** if the only way its weighted sum can be zero is to use weights all equal to zero. A basis has this property by uniqueness. An injective linear map $f$ preserves it, since $\sum c_i f(v_i)=0$ implies $f(\sum c_i v_i)=0=f(0)$ and hence $\sum c_i v_i=0$. Two numbers $a,b$ cannot be independent on the line. If either is zero it already gives a dependence, and otherwise $ba-ab=0$ uses the nonzero weights $b,-a$. Thus a space of dimension at least two cannot inject linearly into the line. Thus at least one later $\mu_a$ equals $\lambda$. The first eigenvalue is at least that later one by ordering and at most $\lambda$ by hypothesis. It equals $\lambda$.

Why compare coordinates of $R(Vx)$? Since $x\in L$, $Vx=\lambda x$, so $R(Vx)=\lambda R(x)$. On the other hand $x=\sum_b x_b e_b$ gives

$$
 Vx=\sum_b x_bV e_b=\sum_b x_b\mu_b e_b
   =\sum_b(\mu_b x_b)e_b .
$$

Equality of the two expressions at any later index is the equation used above. Under the supposition, all later coordinates of both $Rx$ and $Ry$ vanish for $x,y\in L$. Equal first coordinates would thus imply $Rx=Ry$ and $x=y$. The dimension bound encoded as `hm` gives $2\le\dim L$, while this injection gives $\dim L\le \dim\mathbb R=1$. Combining them gives the contradiction $2\le1$ discharged by `omega`.

<details>
<summary>Lean 4 · The dimension contradiction in repeated · SymmetricConjecture2.lean 3091–3128</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L3091-L3128)

```lean
/-! ## 26. Symmetric Conjecture 2 -/

noncomputable section
open Filter Topology MeasureTheory
namespace CSA
set_option autoImplicit false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : E →ₗ[ℝ] E} {d : ℕ} {l : ℝ}

/-- The first coordinate cannot separate a space of dimension at least two.
Some other coordinate of the orthonormal eigenbasis also has eigenvalue l. -/
theorem repeated (hV : V.IsSymmetric) (hd : Module.finrank ℝ E = d+1)
    (hm : 2 ≤ Module.finrank ℝ (Module.End.eigenspace V l)) :
    ∃ j : Fin d, hV.eigenvalues hd j.succ = l := by
  by_contra! h
  let R := basis hV hd
  let L := Module.End.eigenspace V l
  let f : L →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ (Fin d → ℝ)).comp (R.toLinearEquiv.toLinearMap.comp L.subtype)
  have he (x : L) (j : Fin d) : (R x.val).2 j = 0 := by
    have H := hV.eigenvectorBasis_apply_self_apply hd x.val j.succ
    rw [Module.End.mem_eigenspace_iff.mp x.property,map_smul] at H
    change l * (R x.val).2 j = hV.eigenvalues hd j.succ * (R x.val).2 j at H
    exact (mul_eq_zero.mp (show (hV.eigenvalues hd j.succ - l) * (R x.val).2 j = 0 by
      rw [sub_mul,H,sub_self])).resolve_left (sub_ne_zero.mpr (h j))
  have hi : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    apply R.injective
    ext j
    · exact heq
    · rw [he,he]
  have H := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_self] at H
  exact (by omega : ¬2 ≤ 1) (hm.trans H)

variable [MeasurableSpace E] [BorelSpace E]

```

</details>

## A row of the equation

**Sources** · [Causal equation, p. 3](https://arxiv.org/pdf/2411.04990#page=3) · [analytic functions](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Analytic/Basic.lean#L100-L119) · [characterization of projection](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L111) · [Power series for one variable](https://openstax.org/books/calculus-volume-2/pages/6-1-power-series-and-functions) · [Regularity of the specific functions](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L926-L946) · [Lean score and weights](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L947-L994)

We use a sequence, meaning an ordered list indexed by $0,1,\ldots$, to express some functions as limits of finite sums. A **polynomial** is a finite sum of products of numbers and variables, such as $1+2x+3x^2$. The **degree** of a nonzero monomial, a constant times a product of variables, counts the variable factors, including repetitions. Thus $3x^2y$ has degree $2+1=3$. A **power series** allows infinitely many such terms in increasing degree. It converges at an input when the sums through degree $n$ approach a limit as $n$ grows. In one variable, the partial sum through degree $k$ of a power series around $a$ is $c_0+c_1(x-a)+\cdots+c_k(x-a)^k$. Near $a$ means for all $x$ with $|x-a|$ smaller than some fixed positive number. Several variables allow products of coordinate increments, grouped by the total number of factors. For the weighted sums here the denominator is a sum of positive exponentials with at least the self term.

A row means the equation for one current token $x=(u,z)$ with earlier tokens $y_j=(u_j,z_j)$. Use $q$ for its weight on itself and $p_j$ for its weight on $y_j$. Lean's `Net` stores the eigenvalues and a score function. The score must have **real analyticity**, meaning that near each input it agrees with a convergent power series in the changes to the input. Polynomials and exponentials are analytic. Finite sums, products, compositions and quotients with nonzero denominator preserve this property. So does square root at positive arguments. Lean uses `ContDiff ℝ ω` here. These functions have continuous derivatives of all orders, which means they are **smooth**. A derivative of order two is the derivative of the first derivative, and each higher order repeats that operation. Analyticity will also prevent a certain scalar function from vanishing throughout a whole interval.

Separate the earlier terms into $H$ and $G_a$. Let $U,Z_a$ be the components of the whole pull and $\alpha$ its dot product with $x$. Distributing the diagonal map over the weighted sum gives

$$
\begin{aligned}
 H &= \lambda\sum_j p_j u_j,& G_a &=\mu_a\sum_j p_j z_{ja},\\
 U &= q\lambda u+\sum_j p_j\lambda u_j=\lambda q u+H,\\
 Z_a &= q\mu_a z_a+\sum_j p_j\mu_a z_{ja}=\mu_a qz_a+G_a,\\
 \alpha&=uU+\sum_a z_a Z_a,\\
 u' &= U-\alpha u=(\lambda q-\alpha)u+H,\\
 z_a' &= Z_a-\alpha z_a=(\mu_a q-\alpha)z_a+G_a.
\end{aligned}
$$

## Solving for the token from its ratios

**Sources** · [Square roots](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Data/Real/Sqrt.lean#L160-L169) · [Inverse coordinates](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L922-L946) · [Quotient rule](https://openstax.org/books/calculus-volume-1/pages/3-3-differentiation-rules)

In $x=(u,z)$, $u$ measures progress along the selected axis. Away from the equator $u=0$, the same $z$ allows two choices $u=\pm\sqrt{1-\sum_a z_a^2}$. The symbol $\pm$ means take either sign. On either side, ratios will cancel the term that keeps the length fixed. The sign of $u$ decides how to recover the vector from the ratios.

To see what values on a sphere look like without the length constraint, consider its negative half $u<0$. A **chart** is a reversible change to free coordinates on part of a space. Set $v=z/(-u)$ and $S(v)=\sqrt{1+\sum_a v_a^2}$. Then

$$
 S(v)^2=1+\sum_a z_a^2/u^2
       =(u^2+\sum_a z_a^2)/u^2=1/u^2 .
$$

Both $S(v)$ and $1/(-u)$ are positive. Thus $u=-1/S(v)$ and $z=v/S(v)$. Conversely $(-1,v)/S(v)$ has squared length $(1+\sum_a v_a^2)/S(v)^2=1$. Lean calls this inverse `south`. The **pole** is $e$, and `north` is a prefix made entirely of poles.

The sign deserves a check. Since $u<0$, $\sqrt{u^2}=-u$ and

$$
 S(v)=\sqrt{1/u^2}=\frac1{\sqrt{u^2}}=\frac1{-u},
 \qquad -\frac1{S(v)}=u,\qquad
 \frac{v_a}{S(v)}=\frac{z_a}{-u}(-u)=z_a.
$$

Conversely, from $u=-1/S(v)$ and $z_a=v_a/S(v)$ the recovered ratio is $(v_a/S(v))/(1/S(v))=v_a$. The formula works at $v=0$, where $S=1$ and the token is $-e$. It does not involve dividing by zero because $S^2\ge1$. On the equator $u=0$ we simply keep the original variables.

<details>
<summary>Lean 4 · The slope and its inverse · SymmetricConjecture2.lean 922–946</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L922-L946)

```lean
def scale (v : ι → ℝ) : ℝ := √(1 + ∑ i, (v i)^2)
theorem scale_pos (v : ι → ℝ) : 0 < scale v := by unfold scale; positivity
def south (v : ι → ℝ) : Pt ι := (-1 / scale v,fun i => v i / scale v)
def slope (x : Pt ι) : ι → ℝ := fun i => x.2 i / (-x.1)
@[fun_prop] theorem scale_cd : ContDiff ℝ ω (@scale ι _) := by
  unfold scale; fun_prop (disch := intros; positivity)
@[fun_prop] theorem south_cd : ContDiff ℝ ω (@south ι _) := by
  unfold south; fun_prop (disch := exact fun v => (scale_pos v).ne' <;> done)
theorem south_unit (v : ι → ℝ) : UnitPt (south v) := by
  simp only [UnitPt,south,div_pow,← Finset.sum_div,← add_div]
  rw [show (-1:ℝ)^2=1 by norm_num, scale, Real.sq_sqrt (by positivity), div_self (by positivity)]
theorem chart_inv {x : Pt ι} (hx : UnitPt x) (hu : x.1 < 0) :
    scale (slope x) = 1/(-x.1) ∧ south (slope x) = x := by
  have hh : 0 < -x.1 := neg_pos.mpr hu
  have E : scale (slope x) = 1/(-x.1) := by
    apply (sq_eq_sq₀ (scale_pos _).le (by positivity)).mp
    unfold scale
    rw [Real.sq_sqrt (by positivity)]
    simp only [slope,div_pow,← Finset.sum_div,one_pow,neg_sq]
    field_simp [hu.ne]
    unfold UnitPt at hx
    nlinarith
  refine ⟨E,?_⟩
  ext i <;> simp only [south,E,slope] <;> field_simp [hu.ne]

```

</details>

Whenever $u\ne0$ the same ratio makes sense even on the positive side. Let $w=-u$, so $w'=(\lambda q-\alpha)w-H$. Here is the full cancellation behind `field_simp; ring` in `Row.quot`.

$$
\begin{aligned}
 v_a'&=\frac{z_a'w-z_aw'}{w^2}\\
 &=\frac{[(\mu_a q-\alpha)z_a+G_a]w
             -z_a[(\lambda q-\alpha)w-H]}{w^2}\\
 &=\frac{\mu_a q z_aw-\alpha z_aw+G_aw
          -\lambda q z_aw+\alpha z_aw+Hz_a}{w^2}\\
 &=(\mu_a-\lambda)q\,\frac{z_a}{w}
      +\frac{H}{w}\frac{z_a}{w}+\frac{G_a}{w}\\
 &=c_a v_a+g_a,\qquad
 c_a=(\mu_a-\lambda)q+\frac{H}{-u},\qquad g_a=\frac{G_a}{-u}.
\end{aligned}
$$

On the negative side replace $1/(-u)$ by $S(v)$. This gives the free-coordinate velocity `field`. Both $S$ and every softmax denominator stay positive. For $|u|\ge a_0>0$, $|1/(-u)|=1/|u|\le1/a_0$.

Write $y$ for the earlier list and $x(v)=(-1,v)/S(v)$. The free-coordinate velocity is the function

$$
 F_a(y,v)=\big[(\mu_a-\lambda)q(y,x(v))
                   +H(y,x(v))S(v)\big]v_a+G_a(y,x(v))S(v).
$$

It takes values in the space of the remaining coordinates, which has no unit-length condition. In the code `a.1` means the earlier list. `a.2` is the current vector in `Data` and the ratio vector in `Chart`. This prevents confusing the two inputs when comparing `vel` and `field`.

<details>
<summary>Lean 4 · Weights, components, their regularity and the chart equation · SymmetricConjecture2.lean 947–994</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L947-L994)

```lean
/-- Symmetric V in an orthonormal eigenframe. The first coordinate is the
normalized top projection of token one. Another top direction must exist. -/
structure Net (ι : Type) [Fintype ι] where
  lam : ℝ
  pos : 0 < lam
  μ : ι → ℝ
  le : ∀ i, μ i ≤ lam
  top : ∃ i, μ i = lam
  score : Pt ι × Pt ι → ℝ
  smooth : ContDiff ℝ ω score

namespace Net
variable (N : Net ι)
attribute [fun_prop] Net.smooth
def den (a : Data ι κ) := exp (N.score (a.2,a.2)) + ∑ j, exp (N.score (a.2,a.1 j))
def q (a : Data ι κ) := exp (N.score (a.2,a.2)) / N.den a
def p (j : κ) (a : Data ι κ) := exp (N.score (a.2,a.1 j)) / N.den a
def H (a : Data ι κ) := N.lam * ∑ j, N.p j a * (a.1 j).1
def G (i : ι) (a : Data ι κ) := N.μ i * ∑ j, N.p j a * (a.1 j).2 i
def U (a : Data ι κ) := N.lam * N.q a * a.2.1 + N.H a
def Z (i : ι) (a : Data ι κ) := N.μ i * N.q a * a.2.2 i + N.G i a
def radial (a : Data ι κ) := a.2.1 * N.U a + ∑ i, a.2.2 i * N.Z i a
def vel (a : Data ι κ) : Pt ι :=
  (N.U a - N.radial a * a.2.1,fun i => N.Z i a - N.radial a * a.2.2 i)
def C (i : ι) (a : Chart ι κ) :=
  (N.μ i - N.lam) * N.q (a.1,south a.2) + N.H (a.1,south a.2) * scale a.2
def field (a : Chart ι κ) : ι → ℝ := fun i =>
  N.C i a * a.2 i + N.G i (a.1,south a.2) * scale a.2
theorem den_pos (a : Data ι κ) : 0 < N.den a := by unfold den; positivity
theorem q_pos (a : Data ι κ) : 0 < N.q a := div_pos (exp_pos _) (N.den_pos _)
theorem p_pos (j : κ) (a : Data ι κ) : 0 < N.p j a := div_pos (exp_pos _) (N.den_pos _)
@[fun_prop] theorem den_cd : ContDiff ℝ ω (N.den (κ := κ)) := by unfold den; fun_prop
@[fun_prop] theorem q_cd : ContDiff ℝ ω (N.q (κ := κ)) := by
  exact ContDiff.div (by fun_prop) N.den_cd fun a => (N.den_pos a).ne'
@[fun_prop] theorem p_cd (j : κ) : ContDiff ℝ ω (N.p j) := by
  exact ContDiff.div (by fun_prop) N.den_cd fun a => (N.den_pos a).ne'
@[fun_prop] theorem H_cd : ContDiff ℝ ω (N.H (κ := κ)) := by unfold H; fun_prop
@[fun_prop] theorem G_cd (i : ι) : ContDiff ℝ ω (N.G (κ := κ) i) := by unfold G; fun_prop
@[fun_prop] theorem U_cd : ContDiff ℝ ω (N.U (κ := κ)) := by unfold U; fun_prop
@[fun_prop] theorem Z_cd (i : ι) : ContDiff ℝ ω (N.Z (κ := κ) i) := by unfold Z; fun_prop
@[fun_prop] theorem radial_cd : ContDiff ℝ ω (N.radial (κ := κ)) := by unfold radial; fun_prop
@[fun_prop] theorem vel_cd : ContDiff ℝ ω (N.vel (κ := κ)) := by unfold vel; fun_prop
@[fun_prop] theorem C_cd (i : ι) : ContDiff ℝ ω (N.C (κ := κ) i) := by unfold C; fun_prop
@[fun_prop] theorem field_cd : ContDiff ℝ ω (N.field (κ := κ)) := by unfold field; fun_prop
end Net
end CSA
end

```

</details>

In `Row.quot` the assumption $u\ne0$ also gives $-u\ne0$. After the quotient rule, `field_simp` multiplies both sides by $(-u)^2$ and `ring` verifies the numerator identity above. For `Row.chart` we further know $u<0$, so substitution of the inverse coordinates is valid. For `invBdd` the inequality $|u|\ge a>0$ gives $|1/(-u)|=1/|u|\le1/a$.

<details>
<summary>Lean 4 · The quotient rule for a single row · SymmetricConjecture2.lean 1125–1155</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1125-L1155)

```lean
structure Row (N : Net ι) (y : ℝ → κ → Pt ι) (x : ℝ → Pt ι) : Prop where
  unit : ∀ t ≥ 0, UnitPt (x t)
  du : ∀ t ≥ 0, HasDerivAt (fun s => (x s).1) (N.vel (y t,x t)).1 t
  dz : ∀ i t, 0 ≤ t → HasDerivAt (fun s => (x s).2 i) ((N.vel (y t,x t)).2 i) t

def coef (N : Net ι) (i : ι) (a : Data ι κ) :=
  (N.μ i - N.lam) * N.q a + N.H a * (1 / (-a.2.1))
def err (N : Net ι) (i : ι) (a : Data ι κ) := 1 / (-a.2.1) * N.G i a

theorem Row.quot (r : Row N y x) (i : ι) (t : ℝ) (ht : 0 ≤ t) (h : (x t).1 ≠ 0) :
    HasDerivAt (fun s => slope (x s) i)
      (coef N i (y t,x t) * slope (x t) i + err N i (y t,x t)) t := by
  convert (r.dz i t ht).div (r.du t ht).neg (neg_ne_zero.mpr h) using 1
  simp only [Net.vel,Net.Z,Net.U,coef,err,slope,Pi.neg_apply]
  field_simp; ring

theorem Row.chart (r : Row N y x) (t : ℝ) (ht : 0 ≤ t) (h : (x t).1 < 0) :
    HasDerivAt (fun s => slope (x s)) (N.field (y t,slope (x t))) t := by
  rw [hasDerivAt_pi]; intro i
  obtain ⟨e,g⟩ := chart_inv (r.unit _ ht) h
  simp only [Net.field,Net.C,g,e]
  rw [mul_comm (N.G i _)]
  exact r.quot i t ht h.ne

omit [Fintype ι] in
theorem invBdd {a : ℝ} (ha : 0 < a) (h : Tail (fun t => a ≤ |(x t).1|)) :
    Bdd (fun t => 1 / (-(x t).1)) := by
  refine ⟨1/a,h.mono fun t ht => ?_⟩
  rw [abs_div,abs_neg,abs_one]
  exact one_div_le_one_div_of_le ha ht

```

</details>

Pull a score back to coordinates by defining $s_R(b,c)=\beta\langle Q R^{-1}b,K R^{-1}c\rangle$. Since $R^{-1}R x=x$, $s_R(Rx,Ry)=\beta\langle Qx,Ky\rangle$. In these coordinates the value map is $\widehat V(u,z)=(\lambda u,(\mu_a z_a)_a)$. The three fields of `Represents` say $R$ preserves dot products, intertwines the value maps ($RV=\widehat V R$), and preserves scores in this sense. It follows that $R$ preserves Euclidean lengths by taking the square root of the dot product with itself. For the projection, $R^{-1}$ of the retained coordinates is in $L$, and the discarded coordinates are perpendicular to every vector supported in $L$. These two properties characterize $Px$. Hence $R(Px)$ is exactly the retained part `lead` of $Rx$.

**Sources** · [Projection uniqueness](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L111) · [Original projection comparison](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2942-L2966)

Here is the projection argument in coordinates. Write $\rho_a$ for each eigenvalue, including the first, and $X=Rx$. Put $h_a=X_a$ when $\rho_a=\lambda$ and $h_a=0$ otherwise. For retained entries $\rho_a h_a=\lambda h_a$ by equality of the rates. For discarded entries both sides vanish. Therefore $\widehat V h=\lambda h$. With $p=R^{-1}h$,

$$
 R(Vp)=\widehat V(Rp)=\widehat V h=\lambda h=R(\lambda p),
 \qquad Vp=\lambda p .
$$

For $y\in L$, the earlier coordinate comparison gives $(Ry)_a=0$ whenever $\rho_a\ne\lambda$. In the sum below each term has a zero first factor when the entry is retained or a zero second factor when it is discarded.

$$
 \langle x-p,y\rangle
 =\langle Rx-Rp,Ry\rangle
 =\sum_a (X_a-h_a)(Ry)_a=0 .
$$

Why does that determine the answer uniquely? If another $p'\in L$ has the same perpendicularity, subtract the two conditions. The difference $p'-p$ lies in $L$ and is perpendicular to every member of $L$, including itself. Hence $\|p'-p\|^2=0$, so $p'=p$. Thus $p=Px$, which gives $R(Px)=h$.

<details>
<summary>Lean 4 · Building the coordinate model and transporting projection · SymmetricConjecture2.lean 2896–2967</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2896-L2967)

```lean
def bilinear (β : ℝ) (Q K : E →ₗ[ℝ] E) (x y : E) : ℝ := β * ⟪Q x,K y⟫_ℝ

def eigenNet (h : V.IsSymmetric) (hd : Module.finrank ℝ E = d+1)
    (hp : 0 < h.eigenvalues hd 0)
    (ht : ∃ j : Fin d, h.eigenvalues hd j.succ = h.eigenvalues hd 0)
    (β : ℝ) (Q K : E →ₗ[ℝ] E) : Net (Fin d) where
  lam := h.eigenvalues hd 0
  pos := hp
  μ j := h.eigenvalues hd j.succ
  le j := h.eigenvalues_antitone hd (Fin.zero_le _)
  top := ht
  score a := bilinear β Q K ((basis h hd).symm a.1) ((basis h hd).symm a.2)
  smooth := by
    have q : ContDiff ℝ ω Q := Q.toContinuousLinearMap.contDiff
    have k : ContDiff ℝ ω K := K.toContinuousLinearMap.contDiff
    unfold bilinear
    simp only [← basis_ip h hd]
    unfold ip; fun_prop

structure Represents (N : Net ι) (V : E →ₗ[ℝ] E) (β : ℝ) (Q K : E →ₗ[ℝ] E)
    (R : E ≃L[ℝ] Pt ι) : Prop where
  iso : ∀ x y, ip (R x) (R y) = ⟪x,y⟫_ℝ
  eig : ∀ x, R (V x) = value N (R x)
  scores : ∀ x y, N.score (R x,R y) = bilinear β Q K x y

theorem basis_rep (h : V.IsSymmetric) (hd : Module.finrank ℝ E = d+1)
    (hp : 0 < h.eigenvalues hd 0)
    (ht : ∃ j : Fin d, h.eigenvalues hd j.succ = h.eigenvalues hd 0)
    (β : ℝ) (Q K : E →ₗ[ℝ] E) :
    Represents (eigenNet h hd hp ht β Q K) V β Q K (basis h hd) := by
  refine ⟨basis_ip h hd,fun x => ?_,fun x y => ?_⟩
  · ext i
    · simpa only [RCLike.ofReal_real_eq_id, id_eq] using h.eigenvectorBasis_apply_self_apply hd x 0
    · simpa only [RCLike.ofReal_real_eq_id, id_eq] using h.eigenvectorBasis_apply_self_apply hd x i.succ
  · simp [eigenNet]

variable {β : ℝ} {Q K : E →ₗ[ℝ] E} {R : E ≃L[ℝ] Pt ι}
omit [FiniteDimensional ℝ E] in
theorem Represents.rad (a : Represents N V β Q K R) (x : E) : radius (R x) = ‖x‖ := by
  rw [radius,a.iso,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
omit [FiniteDimensional ℝ E] in
theorem Represents.unit (a : Represents N V β Q K R) (x : E) :
    UnitPt (R x) ↔ ‖x‖ = 1 := by
  unfold UnitPt
  rw [← ip_self,a.iso,real_inner_self_eq_norm_sq]
  constructor
  · intro h; nlinarith [norm_nonneg x]
  · intro h; rw [h]; norm_num
theorem Represents.proj (a : Represents N V β Q K R) (x : E) :
    R ((Module.End.eigenspace V N.lam).starProjection x) = lead N (R x) := by
  have H : (Module.End.eigenspace V N.lam).starProjection x = R.symm (lead N (R x)) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · rw [Module.End.mem_eigenspace_iff]
      apply R.injective
      rw [a.eig,map_smul,R.apply_symm_apply]
      ext i
      · rfl
      · by_cases hi : N.μ i = N.lam <;> simp [lead,value,hi]
    · intro w hw
      have hw' := congrArg R (Module.End.mem_eigenspace_iff.mp hw)
      rw [a.eig,map_smul] at hw'
      have H : TopVec N (R w) := by
        intro i hi
        have h1 := congrArg (fun z => z.2 i) hw'
        change N.μ i * (R w).2 i = N.lam * (R w).2 i at h1
        exact (mul_eq_zero.mp (show (N.μ i - N.lam) * (R w).2 i = 0 by
          rw [sub_mul,h1,sub_self])).resolve_left (sub_ne_zero.mpr hi)
      rw [← a.iso,map_sub,R.apply_symm_apply,ip_sym,ip_sub',lead_ip N _ H,sub_self]
  rw [H,R.apply_symm_apply]
end CSA
end

```

</details>

## Why a solution exists for all time

**Sources** · [mean value bound](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Calculus/MeanValue.lean#L442) · [Picard–Lindelöf](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/ODE/PicardLindelof.lean#L593) · [zero solution estimate](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/ODE/Gronwall.lean#L131) · [Grönwall for two paths](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/ODE/Gronwall.lean#L198) · [Teschl, ch. 2](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf)

The entire list is a **configuration** $X$. Its velocity $F(X)$ is the list of the row velocities. Use maximum norms for configurations, including the maximum over token indices. Collecting all scalar derivatives gives the vector derivative, and projecting a vector derivative back to any coordinate recovers its scalar derivative.

<details>
<summary>Lean 4 · Configurations and their earlier tokens · SymmetricConjecture2.lean 1917–1939</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1917-L1939)

```lean
/-! ## 16. Causality, Fubini slices and continuous dependence on initial data -/

noncomputable section
open Filter Topology Set Real
namespace CSA
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped ContDiff
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {N : Net ι} {y : ℝ → κ → Pt ι} {x : ℝ → Pt ι}
open MeasureTheory
open scoped Pointwise NNReal

abbrev Config (ι : Type) (n : ℕ) := Fin (n+1) → Pt ι
abbrev Law (ι : Type) [Fintype ι] (n : ℕ) : Measure (Config ι n) := Measure.pi fun _ => Leb ι
variable {n : ℕ}
def before (i : Fin (n+1)) (j : Fin i.val) : Fin (n+1) := ⟨j.val,j.isLt.trans i.isLt⟩
theorem earlier (i : Fin (n+1)) (j : Fin i.val) : before i j < i := j.isLt
def history (X : ℝ → Config ι n) (i : Fin (n+1)) := fun t j => X t (before i j)
def System (N : Net ι) (X : ℝ → Config ι n) :=
  ∀ i, Row N (history X i) (fun t => X t i)

```

</details>

For clarity, let $X_i$ denote one token path. At a fixed time $t$ set
$D_i(h)=(X_i(t+h)-X_i(t))/h-F_i(X(t))$.
For each coordinate of each $i$, the derivative condition says the corresponding error has absolute value below $\varepsilon$ for $0<|h|<\delta_{ia}$ with some $\delta_{ia}>0$. Take the smallest of the finitely many $\delta_{ia}$. It remains positive, and now the largest error is less than $\varepsilon$. Conversely, each coordinate error is bounded by the maximum error. This gives both directions of the derivative comparison. In the display $F_i$ denotes the whole velocity of token $i$.

<details>
<summary>Lean 4 · Combining the row derivatives · SymmetricConjecture2.lean 1636–1653</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1636-L1653)

```lean
/-! ## 13. Backward Grönwall estimate and transport to initial conditions -/

noncomputable section
open Filter Topology Set Real
namespace CSA
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped ContDiff
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {N : Net ι} {y : ℝ → κ → Pt ι} {x : ℝ → Pt ι}
open MeasureTheory
open scoped Pointwise NNReal

theorem Row.vector (r : Row N y x) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt x (N.vel (y t,x t)) t :=
  (r.du _ ht).prodMk (hasDerivAt_pi.mpr fun i => r.dz i t ht)

```

</details>

Use this rule twice, once within a token and once across tokens. `System.bound` takes the maximum of individual bounds $\|X_i\|\le1$. Then `System.vector` assembles the derivatives for all indices, with the input to each velocity restricted to its own prefix.

<details>
<summary>Lean 4 · The full velocity and its derivative along solutions · SymmetricConjecture2.lean 2010–2016</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2010-L2016)

```lean
def velocity (N : Net ι) (u : Config ι n) : Config ι n :=
  fun i => N.vel ((fun j => u (before i j)),u i)
theorem System.bound {X : ℝ → Config ι n} (r : System N X) :
    ∀ t ≥ 0, ‖X t‖ ≤ 1 := fun _ ht =>
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ((r i).unit _ ht).norm
theorem System.vector {X : ℝ → Config ι n} (r : System N X) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt X (velocity N (X t)) t := hasDerivAt_pi.mpr fun i => (r i).vector _ ht
```

</details>

A map is **Lipschitz** with constant $K$ on a set when $\|f(x)-f(y)\|\le K\|x-y\|$ for every pair there. A closed ball of radius $r$ around zero is the set $\|x\|\le r$. An **open ball** uses the strict inequality. A **neighborhood** of a point contains an open ball of positive radius around it. A set is **open** if it is a neighborhood of each of its points. A set is **compact** if every collection of open sets covering it contains a finite collection that still covers it. In finite dimensions closed balls are compact. A sequence is a list indexed by the nonnegative integers. A subsequence keeps entries at some strictly increasing list of indices. We use two consequences of compactness. On a nonempty compact ball continuous real functions attain their largest and smallest values, and every sequence there has a subsequence tending to a point of the ball. A derivative in several variables, written $Df(x)$, is the linear map giving the first-order change in the output per change in input. Its **operator norm** is the largest length of the image of a unit vector. On a closed ball, a continuous derivative has bounded norm $K$. The mean value bound along the segment between $x$ and $y$ gives the Lipschitz estimate, since that segment stays in the ball.

**Sources** · [Compact balls in finite dimensions](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Normed/Module/FiniteDimension.lean#L587) · [Continuous extrema](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Topology/Order/Compact.lean#L270) · [Mean value bound](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Calculus/MeanValue.lean#L442)

More precisely, $Df(x)$ is the linear map $A$ for which
$\|f(x+h)-f(x)-Ah\|/\|h\|\to0$ as $h\to0$, $h\ne0$. Continuously differentiable means this map exists at each point and varies continuously with the point. For $h\ne0$, its operator norm gives
$\|Ah\|=\|h\|\,\|A(h/\|h\|)\|\le\|h\|\,\|A\|$. If $h=0$ the same inequality reads $0\le0$. A continuous derivative on a compact ball has some finite upper bound $K$. For $0\le s\le1$, the segment from $x$ to $y$ stays in that ball since

$$
 \|(1-s)x+sy\|
 \le(1-s)\|x\|+s\|y\|\le(1-s)r+sr=r .
$$

Along the segment the derivative in $s$ is $Df((1-s)x+sy)(y-x)$, of norm at most $K\|y-x\|$. The mean value bound over the interval of length $1$ gives $\|f(y)-f(x)\|\le K\|y-x\|$. A set containing the whole segment for each pair of its points is called **convex**.

<details>
<summary>Lean 4 · Derivative bound on a ball · SymmetricConjecture2.lean 1625–1635</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1625-L1635)

```lean
theorem lipBall {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (h : ContDiff ℝ ω f)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.closedBall 0 r) := by
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:E) r).exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self hr⟩ (h.continuous_fderiv (by simp)).nnnorm.continuousOn
  exact ⟨_,Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun z _ => h.differentiable (by simp) z) (fun _ hz => hx hz) (convex_closedBall _ _)⟩
end CSA
end

```

</details>

## A speed limit outside the region of interest

**Sources** · [Truncating real numbers](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Algebra/Order/Group/MinMax.lean#L70-L81) · [Norm differences](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Normed/Group/Basic.lean#L544-L551) · [Cutoff in Lean](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2501-L2573)

We can change the equation away from all unit configurations, provided the new solution never leaves those configurations. We first construct the changed solution. Only afterwards do we prove that it stays where the equations agree.

We need control even far from the unit sphere to apply an existence theorem easily. Define

$$
 c(X)=\min(1,\max(0,2-\|X\|)),\qquad F_*(X)=c(X)F(X).
$$

For norm at most one, $2-\|X\|\ge1$, so $c=1$. For norm at least two, $2-\|X\|\le0$, so $c=0$. The triangle inequality $\|x+y\|\le\|x\|+\|y\|$ gives $\|X\|-\|Y\|\le\|X-Y\|$ and the reverse bound by exchanging them. Clipping a number to $[0,1]$ cannot increase a difference. Thus $|c(X)-c(Y)|\le\|X-Y\|$.

To check the clipping bound, suppose $a\le b$. For $p(a)=\max(0,a)$ there are three possibilities. If $b\le0$ then $p(b)-p(a)=0$. If $a\le0\le b$ the difference is $b-0\le b-a$. If $0\le a$ it is $b-a$. Thus $|p(b)-p(a)|\le|b-a|$, also when the order is reversed. Since $\min(1,x)=1-\max(0,1-x)$, the same bound holds for the second clipping step. Finally

$$
 |(2-\|X\|)-(2-\|Y\|)|
 =|\|Y\|-\|X\||\le\|X-Y\|.
$$

On the radius-two ball let $\|F\|\le L$ and let $K$ be a Lipschitz constant. If $X$ is inside, we have

$$
\begin{aligned}
 F_*(X)-F_*(Y)
 &=c(X)F(X)-c(Y)F(X)+c(Y)F(X)-c(Y)F(Y)\\
 &=(c(X)-c(Y))F(X)+c(Y)(F(X)-F(Y)),\\
 \|F_*(X)-F_*(Y)\|&\le L\|X-Y\|+K\|X-Y\|=(L+K)\|X-Y\|.
\end{aligned}
$$

For $Y$ outside the ball the second term is zero. Exchange the points if only $Y$ is inside. When both are outside both outputs vanish. Also $\|F_*\|\le L$ everywhere.

For the last inequality, assume first that both inputs are inside. Then

$$
\begin{aligned}
 \|(c(X)-c(Y))F(X)\|
 &\le \|X-Y\|\,L,\\
 \|c(Y)(F(X)-F(Y))\|
 &\le 1\cdot K\|X-Y\|,\\
 \|c(X)F(X)\|&=|c(X)|\|F(X)\|\le1\cdot L.
\end{aligned}
$$

When only $X$ is inside, the term containing $F(Y)$ is multiplied by zero. No bound on $F(Y)$ outside is needed.

<details>
<summary>Lean 4 · Global bounds after clipping the velocity · SymmetricConjecture2.lean 2501–2573</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2501-L2573)

```lean
/-! ## 21. Global existence for a bounded Lipschitz modification of the field -/

noncomputable section
open Filter Topology Set Real
namespace CSA
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped ContDiff
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {N : Net ι} {y : ℝ → κ → Pt ι} {x : ℝ → Pt ι}
open MeasureTheory
open scoped Pointwise NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def cut (x : E) := min (max (2 - ‖x‖) 0) 1
omit [NormedSpace ℝ E] in
theorem cut_one {x : E} (h : ‖x‖ ≤ 1) : cut x = 1 :=
  min_eq_right (le_max_of_le_left (by linarith))
omit [NormedSpace ℝ E] in
theorem cut_zero {x : E} (h : 2 ≤ ‖x‖) : cut x = 0 := by
  unfold cut; rw [max_eq_right (by linarith),min_eq_left zero_le_one]
omit [NormedSpace ℝ E] in
theorem cut_lip : LipschitzWith 1 (@cut E _) := by
  have H : LipschitzWith 1 (fun x : E => (2:ℝ) - ‖x‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul,Real.dist_eq,sub_sub_sub_cancel_left,dist_eq_norm_sub,abs_sub_comm]
    exact abs_norm_sub_norm_le x y
  exact (H.max_const 0).min_const 1
omit [NormedSpace ℝ E] in
theorem cut_bound (x : E) : ‖cut x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cut x from le_min (le_max_right _ _) zero_le_one)]
  exact min_le_right _ _

omit [NormedSpace ℝ E] in
theorem cut_continuous : Continuous (@cut E _) := by unfold cut; fun_prop

theorem cutoff [ProperSpace E] {f : E → E} (h : ContDiff ℝ ω f) :
    ∃ K L : ℝ≥0, LipschitzWith K (fun x => cut x • f x) ∧ ∀ x, ‖cut x • f x‖ ≤ L := by
  obtain ⟨K,hK⟩ := lipBall h (show (0:ℝ) ≤ 2 by norm_num)
  obtain ⟨a,_,ha⟩ := (isCompact_closedBall (0:E) 2).exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self (by norm_num)⟩ h.continuous.nnnorm.continuousOn
  let L := ‖f a‖₊
  have H (x : E) (hx : ‖x‖ ≤ 2) : ‖f x‖ ≤ L := ha (by simpa [Metric.mem_closedBall] using hx)
  let g := fun x => cut x • f x
  have pair (x y : E) (hx : ‖x‖ ≤ 2) : dist (g x) (g y) ≤ ↑(L+K) * dist x y := by
    apply le_trans (dist_triangle _ (cut y • f x) _)
    rw [NNReal.coe_add,add_mul]
    apply add_le_add
    · change dist (cut x • f x) _ ≤ _
      rw [dist_eq_norm_sub,← sub_smul,norm_smul,mul_comm (L:ℝ)]
      have A := (@cut_lip E _).dist_le_mul x y
      rw [NNReal.coe_one,one_mul,dist_eq_norm_sub] at A
      exact mul_le_mul A (H _ hx) (norm_nonneg _) dist_nonneg
    · rcases le_total ‖y‖ 2 with hy|hy
      · unfold g; rw [dist_smul₀]
        exact (mul_le_of_le_one_left dist_nonneg (cut_bound y)).trans
          (hK.dist_le_mul x (by simpa [Metric.mem_closedBall] using hx)
            y (by simpa [Metric.mem_closedBall] using hy))
      · simp only [g,cut_zero hy,zero_smul,dist_self]; positivity
  refine ⟨L+K,L,LipschitzWith.of_dist_le_mul ?_,?_⟩
  · intro x y
    rcases le_total ‖x‖ 2 with hx|hx
    · exact pair _ _ hx
    rcases le_total ‖y‖ 2 with hy|hy
    · rw [dist_comm,dist_comm x y]; exact pair _ _ hy
    · simp only [cut_zero hx,cut_zero hy,zero_smul,dist_self]; positivity
  · intro x
    rcases le_total ‖x‖ 2 with hx|hx
    · rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) (cut_bound x)).trans (H _ hx)
    · simp [cut_zero hx]

```

</details>

## Joining short solutions and preserving length

**Sources** · [Picard–Lindelöf on a closed interval](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/ODE/PicardLindelof.lean#L593) · [Grönwall for zero initial error](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/ODE/Gronwall.lean#L131) · [Teschl, chapter 2](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf)

A sequence is **Cauchy** when for every positive tolerance all pairs of sufficiently late entries are closer than that tolerance. A space is **complete** when every such sequence has a limit in the space. We use completeness of the reals. For a finite list of real coordinates a Cauchy sequence is Cauchy in each coordinate and hence converges in each. Taking the maximum over finitely many errors gives convergence of the whole list. This checks the completeness hypothesis of the existence theorem.

The **Picard–Lindelöf theorem** used here supplies a solution for a time-independent Lipschitz velocity field over a time interval of half-length $r$ if the available spatial ball accommodates the bound on speed times $r$. It also supplies uniqueness on overlaps from a common start. Here any $r>0$ works with spatial radius $Lr$. To define the value at time $t$ choose the solution for $r=|t|+1$. For each nearby $s$ the solutions chosen at $s$ and $t$ agree throughout their common interval around zero. In particular at $s$ they agree since $|s|<|t|+1$ for $s$ sufficiently close to $t$. So the assembled path agrees locally with a differentiable solution everywhere.

In detail, let $X_r$ solve the modified equation on $(-r,r)$ with the fixed initial condition. Each such interval contains zero. If $|s-t|<1/2$, then
$|s|\le|t|+|s-t|<|t|+1/2<|t|+1$ and $|s|<|s|+1$.
Thus $s$ is in both intervals and uniqueness there gives
$X_{|s|+1}(s)=X_{|t|+1}(s)$. The assembled function $s\mapsto X_{|s|+1}(s)$ agrees near $t$ with one fixed solution. This is why we use its derivative without differentiating a choice of radius.

<details>
<summary>Lean 4 · Joining solutions on overlapping intervals · SymmetricConjecture2.lean 2574–2605</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2574-L2605)

```lean
theorem whole [CompleteSpace E] {g : E → E} {K L : ℝ≥0} (hg : LipschitzWith K g)
    (hb : ∀ x, ‖g x‖ ≤ L) (u : E) :
    ∃ X : ℝ → E, X 0 = u ∧ ∀ t, HasDerivAt X (g (X t)) t := by
  have localSol (r : ℝ) (hr : 0 < r) : ∃ X : ℝ → E, X 0 = u ∧
      ∀ t ∈ Ioo (-r) r, HasDerivAt X (g (X t)) t := by
    let a : ℝ≥0 := ⟨(L:ℝ) * r, by positivity⟩
    let t0 : Icc (-r) r := ⟨0,by constructor <;> linarith⟩
    have H : IsPicardLindelof (fun _ => g) t0 u a 0 L K := by
      exact ⟨fun _ _ => hg.lipschitzOnWith,fun _ _ => continuousOn_const,fun _ _ _ _ => hb _,
        by simp [t0,a]⟩
    obtain ⟨X,hx,hd⟩ := H.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨X,hx,fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  let r := fun t : ℝ => |t| + 1
  have hr (t : ℝ) : 0 < r t := by unfold r; positivity
  have ht (t : ℝ) : t ∈ Ioo (-r t) (r t) := abs_lt.mp (lt_add_one _)
  choose X hx hd using fun t => localSol (r t) (hr t)
  let Y := fun t => X t t
  refine ⟨Y,hx 0,fun t => ?_⟩
  apply (hd t t (ht t)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (ht t).1 (ht t).2] with s hs
  let m := min (r s) (r t)
  have hm := lt_min (hr s) (hr t)
  have sub (a : ℝ) (ha : m ≤ r a) : Ioo (-m) m ⊆ Ioo (-(r a)) (r a) :=
    Ioo_subset_Ioo (neg_le_neg ha) ha
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => g) (f := X s) (g := X t) (s := fun _ => univ)
    (fun _ _ => hg.lipschitzOnWith) (show (0:ℝ) ∈ Ioo (-m) m from ⟨neg_neg_of_pos hm,hm⟩)
    (fun x h => ⟨hd s x (sub s (min_le_left _ _) h),trivial⟩)
    (fun x h => ⟨hd t x (sub t (min_le_right _ _) h),trivial⟩) ((hx s).trans (hx t).symm)
    (abs_lt.mp (lt_min (abs_lt.mpr (ht s)) (abs_lt.mpr hs)))
end CSA
end

```

</details>

For one row set $f=\|x\|_2^2-1$. In this computation all lengths of a row use the Euclidean norm. The cutoff $c(X)$ still uses the maximum norm of the full configuration. Along the modified motion,

$$
\begin{aligned}
 f'&=2\langle x,x'\rangle
   =2\langle x,c(X)(h-\alpha x)\rangle\\
   &=2c(X)(\langle x,h\rangle-\alpha\langle x,x\rangle)\\
   &=2c(X)(\alpha-\alpha\|x\|_2^2)
    =2c(X)\alpha(1-\|x\|_2^2)=-2c(X)\alpha f .
\end{aligned}
$$

On any finite interval $[0,T]$ the continuous coefficient has absolute value bounded by some $K$. The **Grönwall estimate** says that growth bounded by $K$ times the current size magnifies initial size by at most $e^{Kt}$. In particular $f(0)=0$ and $|f'|\le K|f|$ give $|f(t)|\le e^{Kt}0=0$. Each row remains unit, so $\|X\|\le1$ in the maximum norm, $c(X)=1$ and the solution solves the unmodified equation.

<details>
<summary>Lean 4 · Preserving every sphere and removing the cutoff · SymmetricConjecture2.lean 2606–2671</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2606-L2671)

```lean
/-! ## 22. Preservation of unit norm and construction of the solution map -/

noncomputable section
open Filter Topology Set Real
namespace CSA
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped ContDiff
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {N : Net ι} {y : ℝ → κ → Pt ι} {x : ℝ → Pt ι}
open MeasureTheory
open scoped Pointwise NNReal
variable {n : ℕ} {X : ℝ → Config ι n}

theorem normDeriv {t : ℝ} {a : Pt ι} (h : HasDerivAt x a t) :
    HasDerivAt (fun s => ip (x s) (x s) - 1) (2 * ip (x t) a) t := by
  have du := (ContinuousLinearMap.fst ℝ ℝ (Vec ι)).hasFDerivAt.comp_hasDerivAt _ h
  have dz := hasDerivAt_pi.mp
    ((ContinuousLinearMap.snd ℝ ℝ (Vec ι)).hasFDerivAt.comp_hasDerivAt _ h)
  convert ((du.mul du).add (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (dz i).mul (dz i)))).sub_const 1 using 1
  simp [ip, Finset.mul_sum,mul_add, two_mul,mul_comm,Finset.sum_add_distrib]
  ring

theorem keepUnit (h : ∀ t, HasDerivAt X (cut (X t) • velocity N (X t)) t)
    (hu : ∀ i, UnitPt (X 0 i)) (i : Fin (n+1)) (T : ℝ) (hT : 0 ≤ T) : UnitPt (X T i) := by
  let f := fun t => ip (X t i) (X t i) - 1
  let a := fun t => (history X i t,X t i)
  let c := fun t => -2 * cut (X t) * N.radial (a t)
  have D (t : ℝ) : HasDerivAt f (c t * f t) t := by
    convert normDeriv (hasDerivAt_pi.mp (h t) i) using 1
    change c t * f t = 2 * ip (X t i) (cut (X t) • N.vel (a t))
    rw [ip_smul',vel_eq,ip_sub',ip_smul']
    have E : N.radial (a t) = ip (X t i) (meanVel N (a t)) := by rw [meanVel_eq]; rfl
    unfold c f
    rw [E]
    change -2 * cut (X t) * ip (X t i) (meanVel N (a t)) * (ip (X t i) (X t i) - 1) =
      2 * (cut (X t) * (ip (X t i) (meanVel N (a t)) -
      ip (X t i) (meanVel N (a t)) * ip (X t i) (X t i)))
    ring
  have cx : Continuous X := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have cc : Continuous c := (continuous_const.mul (cut_continuous.comp cx)).mul
    (N.radial_cd.continuous.comp (show Continuous a by unfold a history; fun_prop))
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn cc.continuousOn
  have hz : f 0 = 0 := sub_eq_zero.mpr ((ip_self _).trans (hu i))
  have H := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := f)
    (f' := fun t => c t * f t) (K := K) (a := 0) (b := T)
    (fun t _ => (D t).continuousAt.continuousWithinAt)
    (fun t _ => (D t).hasDerivWithinAt) hz
    (fun t ht => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK t (Ico_subset_Icc_self ht)) (norm_nonneg _)) T (right_mem_Icc.mpr hT)
  exact (ip_self _).symm.trans (sub_eq_zero.mp H)

theorem system_exists (N : Net ι) (u : Config ι n) (hu : ∀ i, UnitPt (u i)) :
    ∃ X : ℝ → Config ι n, X 0 = u ∧ System N X := by
  have cd : ContDiff ℝ ω (velocity N (n := n)) := by unfold velocity; fun_prop
  obtain ⟨K,L,hl,hb⟩ := cutoff cd
  obtain ⟨Z,hz,hd⟩ := whole hl hb u
  have H := keepUnit hd (by rw [hz]; exact hu)
  refine ⟨Z,hz,fun i => Row.of_vector (H i) (fun t ht => ?_)⟩
  have e := cut_one (show ‖Z t‖ ≤ 1 from
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => (H j t ht).norm)
  have G := hd t
  rw [e,one_smul] at G
  exact hasDerivAt_pi.mp G i

```

</details>

## Why a start fixes its future

**Sources** · [Accumulated change](https://openstax.org/books/calculus-volume-1/pages/5-3-the-fundamental-theorem-of-calculus) · [Grönwall comparison](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/ODE/Gronwall.lean#L198) · [Row uniqueness and causal dependence](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1964-L2009)

The **integral** of a continuous real function over a finite time interval is the limit of sums of height times width as the widest piece shrinks to zero. A vector integral uses each coordinate separately. The fundamental theorem of calculus identifies the accumulated derivative with the change in the original function. The triangle inequality applied to each finite sum gives the bound on the length of an integral by the integral of lengths.

For clarity, the distance version of the same estimate comes from adding up velocities. Write $\int_0^t f(s)\,ds$ for accumulated change, the limit of sums of values times small interval lengths. Its derivative is $f(t)$ for continuous $f$. Let $D(t)=\|X(t)-Y(t)\|$. Subtract the initial values and the accumulated velocities and use the triangle inequality. If both solve the same equation with Lipschitz constant $K$, then

$$
 D(t)\le D(0)+\int_0^t K D(s)\,ds=:B(t),\qquad B'=KD\le KB .
$$

Here $:=$ names the expression on the other side. Now $(e^{-Kt}B)'=e^{-Kt}(B'-KB)\le0$, so $D(t)\le B(t)\le e^{Kt}B(0)=e^{Kt}D(0)$. At equal starts this gives uniqueness. For a fixed time it also gives continuous dependence on the start.

To see the intermediate inequalities, subtract the two equations after integrating from $0$ to $t$.

$$
\begin{aligned}
 X(t)-Y(t)
 &=X(0)-Y(0)+\int_0^t[F(X(s))-F(Y(s))]\,ds,\\
 D(t)&\le D(0)+\int_0^t\|F(X(s))-F(Y(s))\|\,ds\\
 &\le D(0)+\int_0^t K\|X(s)-Y(s)\|\,ds=B(t).
\end{aligned}
$$

We have $B(0)=D(0)$ and $B'=KD\le KB$ because $K\ge0$. The product rule gives
$-Ke^{-Kt}B+e^{-Kt}B'=e^{-Kt}(B'-KB)\le0$.
The mean value theorem gives $e^{-Kt}B(t)\le e^0 B(0)=D(0)$. Multiply by $e^{Kt}>0$. With equal starts $0\le D(t)\le e^{Kt}\cdot0=0$.
For a fixed $t$, an initial error smaller than $\varepsilon e^{-Kt}$ yields a final error below $e^{Kt}\varepsilon e^{-Kt}=\varepsilon$.

For one row with a fixed earlier history the same reasoning works because the Lipschitz constant can be chosen on the joint ball for the row and its earlier tokens. If two lists have equal initial entries before position $i$, their first rows coincide, then their second rows coincide, and so on through $i-1$. This is **induction**. We verify a first case and show that knowing every earlier case gives the next one. Varying the start of row $i$ cannot change its prefix at any later time.

<details>
<summary>Lean 4 · Uniqueness with the same earlier rows and causality · SymmetricConjecture2.lean 1964–2009</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1964-L2009)

```lean
theorem Row.replace {u : ℝ → κ → Pt ι} (h : Row N y x) (he : ∀ t ≥ 0, u t = y t) :
    Row N u x := by
  refine ⟨h.unit,fun t ht => ?_,fun i t ht => ?_⟩
  · rw [he _ ht]; exact h.du _ ht
  · rw [he _ ht]; exact h.dz i _ ht

theorem row_unique {z : ℝ → Pt ι} (r : Row N y x) (s : Row N y z)
    (hu : ∀ t ≥ 0, ‖y t‖ ≤ 1) (h : x 0 = z 0) : ∀ t ≥ 0, x t = z t := by
  intro T hT
  obtain ⟨K,hK⟩ := lipBall (N.vel_cd (κ := κ)) zero_le_one
  let v := fun t a => N.vel (y t,a)
  let S := fun _ : ℝ => Metric.closedBall (0:Pt ι) 1
  have H : ∀ t ∈ Ico 0 T, LipschitzOnWith K (v t) (S t) := by
    intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    have mem : ∀ a ∈ S t, (y t,a) ∈ Metric.closedBall (0:Data ι κ) 1 := by
      intro a ha
      rw [Metric.mem_closedBall,dist_zero_right, Prod.norm_mk]
      exact max_le (hu _ ht.1) (by simpa [S,Metric.mem_closedBall] using ha)
    intro a ha b hb
    simpa [v,Prod.dist_eq,dist_nonneg] using hK.dist_le_mul _ (mem _ ha) _ (mem _ hb)
  have mem : ∀ x, Row N y x → ∀ t ∈ Ico 0 T, x t ∈ S t :=
    fun x r t ht => by simpa [S,Metric.mem_closedBall] using (r.unit _ ht.1).norm
  have hm := dist_le_of_trajectories_ODE_of_mem (f := x) (g := z) H
    (fun t ht => (r.vector _ ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (r.vector _ ht.1).hasDerivWithinAt) (mem _ r)
    (fun t ht => (s.vector _ ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (s.vector _ ht.1).hasDerivWithinAt) (mem _ s)
    (δ := 0) (by rw [h,dist_self]) T (right_mem_Icc.mpr hT)
  simpa using hm

theorem System.causal {X Z : ℝ → Config ι n} (r : System N X) (s : System N Z)
    {i : Fin (n+1)} (h : ∀ j < i, X 0 j = Z 0 j) :
    ∀ t ≥ 0, history X i t = history Z i t := by
  have H : ∀ j < i, ∀ t ≥ 0, X t j = Z t j := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hj
      have hh : ∀ t ≥ 0, history X j t = history Z j t :=
        fun t ht => funext fun k => ih _ (earlier _ _) ((earlier _ _).trans hj) _ ht
      exact row_unique (r j) ((s j).replace hh)
        (fun t ht => (pi_norm_le_iff_of_nonneg zero_le_one).mpr
          fun k => ((r (before j k)).unit t ht).norm) (h j hj)
  exact fun t ht => funext fun k => H _ (earlier _ _) t ht

```

</details>

Now allow all initial rows to vary. Both trajectories remain in the closed ball of radius one, where the full velocity has a Lipschitz bound $K$. For any fixed $T\ge0$, the same distance estimate gives a single multiplier $C=e^{KT}>0$ for the whole configuration. In `dep` the starting time is zero, so the exponent $K(T-0)$ simplifies to $KT$.

<details>
<summary>Lean 4 · Continuous dependence for the whole configuration · SymmetricConjecture2.lean 2017–2036</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2017-L2036)

```lean
theorem dep (N : Net ι) (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Z : ℝ → Config ι n, System N X → System N Z →
      dist (X T) (Z T) ≤ C * dist (X 0) (Z 0) := by
  have cd : ContDiff ℝ ω (velocity N (n := n)) := by unfold velocity; fun_prop
  obtain ⟨K,hK⟩ := lipBall cd zero_le_one
  refine ⟨exp (K*T),exp_pos _,fun X Z r s => ?_⟩
  have mem : ∀ x : ℝ → Config ι n, System N x → ∀ t ∈ Ico 0 T, x t ∈ Metric.closedBall 0 1 :=
    fun x r t ht => by simpa [Metric.mem_closedBall] using r.bound t ht.1
  have hm := dist_le_of_trajectories_ODE_of_mem (f := X) (g := Z)
    (v := fun _ => velocity N) (s := fun _ => Metric.closedBall 0 1) (a := 0) (b := T)
    (fun _ _ => hK)
    (fun t ht => (r.vector _ ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (r.vector _ ht.1).hasDerivWithinAt) (mem _ r)
    (fun t ht => (s.vector _ ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (s.vector _ ht.1).hasDerivWithinAt) (mem _ s)
    le_rfl T (right_mem_Icc.mpr hT)
  simpa only [sub_zero,mul_comm] using hm
end CSA
end

```

</details>

For equal starts `system_unique` substitutes $X(0)=Y(0)$ into this bound. The right side becomes $C\,\operatorname{dist}(Y(0),Y(0))=C\cdot0=0$. A distance is nonnegative, so it must equal zero. Thus $X(T)=Y(T)$ for the arbitrary $T\ge0$.

<details>
<summary>Lean 4 · Uniqueness for the full system · SymmetricConjecture2.lean 2672–2676</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2672-L2676)

```lean
theorem system_unique {Y : ℝ → Config ι n} (h : System N X) (k : System N Y)
    (e : X 0 = Y 0) (t : ℝ) (ht : 0 ≤ t) : X t = Y t := by
  obtain ⟨_,_,H⟩ := dep N n ht
  simpa [e] using H X Y h k

```

</details>

## Returning to the original coordinates

**Sources** · [Linear changes of coordinates](https://linear.axler.net/) · [Composing derivatives](https://openstax.org/books/calculus-volume-1/pages/3-6-the-chain-rule) · [Transporting the velocity and both solution directions](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L3006-L3042)

We need both directions of this calculation. One takes a constructed path back to the original coordinates. The other converts a path someone else supplies into one to which the uniqueness estimate applies.

Finally a coordinate change preserves the equation. For each visible $j$, the score equality gives identical $p_{ij}$ and $R(Vx_j)=\widehat V R x_j$. Linearity gives $Rh_i=\sum_j p_{ij}\widehat V R x_j$. Therefore

$$
 R(h_i-\langle x_i,h_i\rangle x_i)
 =Rh_i-\langle Rx_i,Rh_i\rangle Rx_i .
$$

Taking a derivative commutes with a fixed continuous linear map. Let $h$ now denote a nonzero increment in time. By linearity,

$$
 \frac{Rx(t+h)-Rx(t)}h
 =\frac{R(x(t+h)-x(t))}h
 =R\left(\frac{x(t+h)-x(t)}h\right)
 \longrightarrow R x'(t).
$$

The last step uses continuity of $R$. Write $F$ for the original velocity of the whole list and $\widehat F$ for the velocity after changing coordinates. The preceding calculation of the pull gives $RF(X)=\widehat F(RX)$, with $R$ applied to each token.

- **Encode.** Given a solution $X$ in the original coordinates, put $Y=RX$. Then $Y'=RX'=RF(X)=\widehat F(RX)=\widehat F(Y)$. The inner product calculation gives unit length of every row.
- **Decode.** Given a solution $Y$ in the new coordinates with $Y(0)=Ru$, put $X=R^{-1}Y$. We have $X(0)=R^{-1}Ru=u$. Inner products again preserve lengths. Also $X'=R^{-1}Y'$. Apply $R$ to this equation to get $RX'=Y'=\widehat F(Y)=\widehat F(RX)=RF(X)$. Since $R$ is injective, $X'=F(X)$.

These two directions justify doing the entire convergence argument in the coordinates chosen here. In the next chapter we will arrange that the predicted limit points along the first coordinate.

<details>
<summary>Lean 4 · Moving between the two systems · SymmetricConjecture2.lean 3006–3042</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L3006-L3042)

```lean
omit [FiniteDimensional ℝ E] in
theorem Represents.drift (a : Represents N V β Q K R)
    (x : Fin (n+1) → E) (i : Fin (n+1)) :
    R (CSA.drift β Q K V x i) =
      N.vel ((fun j => R (x (before i j))),R (x i)) := by
  let z := ((fun j => R (x (before i j))),R (x i))
  have h : R (drive β Q K V x i) = meanVel N z := by
    simp only [drive,meanVel,Net.p,Net.q,Net.den,z,map_add,map_sum,map_smul,a.eig,a.scores]
  rw [CSA.drift,map_sub,map_smul,← a.iso,h,vel_eq]

omit [FiniteDimensional ℝ E] in
theorem Represents.encode (a : Represents N V β Q K R) {x : ℝ → Fin (n+1) → E}
    (hx : CSAFlow β Q K V u x) : System N (fun t i => R (x t i)) := by
  intro i
  apply Row.of_vector (fun t ht => (a.unit _).mpr (hx.unit _ t ht))
  intro t ht
  have H := R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (hx.ode i t ht)
  change HasDerivAt (fun t => R (x t i)) (R (CSA.drift β Q K V (x t) i)) t at H
  rw [a.drift] at H
  exact H

omit [FiniteDimensional ℝ E] in
theorem Represents.decode (a : Represents N V β Q K R) (h : System N X)
    (h0 : X 0 = coords R u) :
    CSAFlow β Q K V u (fun t i => R.symm (X t i)) := by
  constructor
  · intro i; simp [h0,coords,dir]
  · intro i t ht
    rw [← a.unit, R.apply_symm_apply]
    exact (h i).unit _ ht
  · intro i t ht
    have H := R.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ ((h i).vector t ht)
    convert H using 1
    apply R.injective
    simp [a.drift]
    rfl

```

</details>

---

[All chapters](README.md) · [Previous](01-start.md) · [Next](03-rows.md) · [Printable guide](consensus-guide.pdf)
