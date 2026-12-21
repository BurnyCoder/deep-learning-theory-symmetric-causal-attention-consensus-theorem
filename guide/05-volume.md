[All chapters](README.md) · [Previous](04-limits.md) · [Next](06-consensus.md) · [Printable guide](consensus-guide.pdf)

# Why opposite-side limits are rare

## The linear approximation at rest

**Sources** · [A derivative as a linear approximation](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Calculus/FDeriv/Defs.lean#L101-L118) · [The slope derivative](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1480-L1552) · [Expansion with a repeated eigenvalue in Yi, Theorem 6.2](https://arxiv.org/pdf/2611.39030#page=11) · [Earlier instability theorem assuming convergence](https://github.com/fxeqxmulfx/transformer/blob/9cda45b7fb29ec7a11673868aa22d850bc908b98/src/Transformer/Causal/Section4_SubspaceLimitInstability.lean#L83-L112)

Here $w$ will denote the whole limiting slope $\bar v$ of Chapter 4. It may be zero. The earlier vector recording a direction along a ray has finished its job. A **rest point** of a velocity function is an input at which the velocity equals zero. The problem is now to bound the size of the set of starts reaching any such point. We first study how the difference of two nearby paths changes. A **linear approximation** replaces the change in velocity near a known input by the derivative applied to the small displacement.

Fix the same good prefix for every solution in this chapter. The slope field is $F(y,v)$ with prefix $y$ and slope $v$. With the frozen prefix $p$ its coordinates are $F_i(p,v)=C_i(p,v)v_i$. At a rest point $w$ put $d_i=C_i(p,w)$, so $d_i w_i=0$. A **partial derivative** in $v$ means that the other input $p$ stays fixed. Write $A$ for this derivative of $F$ here, independently of the earlier score notation. Substituting $w+tz$ and differentiating at $t=0$ gives

$$
\begin{aligned}
 (Az)_i&=\left.\frac{d}{dt}\right|_{t=0}
             [C_i(p,w+tz)(w_i+tz_i)]\\
 &=D_vC_i(p,w)[z]\,w_i+C_i(p,w)z_i\\
 &=d_i z_i+w_i D_v C_i(p,w)[z].
\end{aligned}
$$

For $w_i,w_k$ both nonzero, $d_i=d_k=0$. Subtract them to get $0=d_i-d_k=(\mu_i-\mu_k)q$. Positivity of $q$ implies $\mu_i=\mu_k$. Thus $C_i$ and $C_k$ are identical functions and have the same derivative. Call this single linear function $L$ (take zero when $w=0$). A linear function from vectors to numbers is a **covector**. We have

$$
 (Az)_i=d_i z_i+w_i L(z),\qquad d_iw_i=0 .
$$

The map $z\mapsto wL(z)$ has all its outputs, called its image, inside one line, so its **rank**, the dimension of that image, is at most one. For the extra top coordinate $j$ found earlier, $d_j=(\lambda-\lambda)q+HS(w)=HS(w)>0$. Thus $w_j=0$. This is precisely where a second top direction matters.

For the differentiation, let $a(t)=C_i(p,w+tz)$ and $b(t)=w_i+tz_i$. Then $a(0)=d_i$, $a'(0)=D_vC_i(p,w)[z]$, $b(0)=w_i$ and $b'(0)=z_i$. Apply $(ab)'=a'b+ab'$ at zero to get the displayed expression. Why does one linear function $L$ suffice? If $w_i=0$, the derivative multiplying it makes no contribution. Otherwise $0=d_iw_i$ forces $d_i=0$. Choose a single nonzero $w_k$. For every nonzero $w_i$,

$$
 0=d_i-d_k
 =(\mu_i-\lambda)q+HS(w)-(\mu_k-\lambda)q-HS(w)
 =(\mu_i-\mu_k)q .
$$

Since $q>0$ the two eigenvalues agree. Thus the formulas for the two functions $C_i$ and $C_k$ agree at every input and so do their derivatives. For $w=0$ the entire term $wL(z)$ vanishes. All outputs of $z\mapsto wL(z)$ are multiples of $w$, which explains the term **rank one** when the image is nonzero.

<details>
<summary>Lean 4 · Differentiation and the common rank-one term · SymmetricConjecture2.lean 1480–1552</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1480-L1552)

```lean
/-! ## 11. Linearization at a frozen equilibrium -/

noncomputable section
open Filter Topology Set Real
namespace CSA
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped ContDiff
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {N : Net ι} {y : ℝ → κ → Pt ι} {x : ℝ → Pt ι}

def dc (κ : Type) [Fintype κ] (N : Net ι) (w : Vec ι) (i : ι) : Cov ι :=
  (fderiv ℝ (N.C i) (north (κ := κ),w)).comp (ContinuousLinearMap.inr ℝ _ _)

theorem linearize (κ : Type) [Fintype κ] (N : Net ι) (w z : Vec ι) (i : ι) :
    partialD N.field (north (κ := κ)) w z i =
      N.C i (north (κ := κ),w) * z i + w i * dc κ N w i z := by
  let p : κ → Pt ι := north
  let u := fun t : ℝ => w + t • z
  have e : u 0 = w := by simp [u]
  have du : HasDerivAt u z 0 := by
    simpa [u] using (((hasDerivAt_id' (0:ℝ)).smul_const z).const_add w)
  have path := (hasDerivAt_const (0:ℝ) p).prodMk du
  have a := (N.field_cd.differentiable (by simp) (p,u 0)).hasFDerivAt.comp_hasDerivAt 0 path
  have b := ((N.C_cd i).differentiable (by simp) (p,u 0)).hasFDerivAt.comp_hasDerivAt 0 path
  have A := hasDerivAt_pi.mp a i
  have B := b.mul (hasDerivAt_pi.mp du i)
  have eq : (fun t => N.field (p,u t) i) = (fun t => N.C i (p,u t) * (u t i)) := by
    funext t
    simp [Net.field,Net.G,p,north,pole]
  simp only [Function.comp_apply,eq,e] at A B
  change fderiv ℝ N.field (p,w) (0,z) i = N.C i (p,w) * z i +
    w i * fderiv ℝ (N.C i) (p,w) (0,z)
  have H := A.unique B
  rw [H]; ring

variable [Nonempty κ]
theorem Net.atTopDir (N : Net ι) {j : ι} (hj : N.μ j = N.lam) (w : Vec ι) :
    0 < N.C j (north (κ := κ),w) := by
  rw [Net.C,hj,sub_self,zero_mul,zero_add]
  apply mul_pos _ (scale_pos _)
  apply mul_pos N.pos
  exact Finset.sum_pos (fun i _ => mul_pos (N.p_pos _ _) zero_lt_one) Finset.univ_nonempty

theorem saddle {w : Vec ι} (hw : Rest κ N w) :
    ∃ B b, Instability (partialD N.field (north (κ := κ)) w) B b := by
  let d := fun i => N.C i (north (κ := κ),w)
  have H : ∃ L : Cov ι, ∀ i, w i ≠ 0 → dc κ N w i = L := by
    by_cases h : ∃ i, w i ≠ 0
    · obtain ⟨k,hk⟩ := h
      refine ⟨dc κ N w k,fun i hi => ?_⟩
      have h1 := (mul_eq_zero.mp (hw i)).resolve_right hi
      have h2 := (mul_eq_zero.mp (hw k)).resolve_right hk
      unfold Net.C at h1 h2
      have e : N.μ i = N.μ k := by
        apply mul_right_cancel₀ (N.q_pos (north (κ := κ),south w)).ne'
        linarith
      unfold dc Net.C
      simp only [e]
    · exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩
  obtain ⟨L,hL⟩ := H
  obtain ⟨j,hj⟩ := N.top
  refine rankOne _ w d L ?_ hw j (N.atTopDir hj w)
  intro z i
  rw [linearize]
  by_cases h : w i = 0
  · simp [d,h]
  · rw [hL i h]

end CSA
end

```

</details>

## Building a test for pairs of paths

**Sources** · [Axler, ch. 3, linear functionals](https://linear.axler.net/) · [finite covers and compactness](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Topology/Compactness/Compact.lean#L177-L184)

The symbols $Q$ and $L$ in this local calculation name a scalar test and a covector. The query map and the leading eigenspace from Chapter 1 play no role in the notation here. We call a point **unstable** in the sense used here if nearby differences in at least one direction cannot stay small indefinitely while both paths remain in a specified neighborhood. The proof constructs a numerical test with that consequence.

A **bilinear form** $B(x,y)$ is a number linear in each input separately. It is symmetric if $B(x,y)=B(y,x)$. Its **quadratic form** is $Q(z)=B(z,z)$. It need not always be positive. We want one direction with $Q>0$, a number $b>0$, and the strict inequality $B(z,Az)>bQ(z)$ for each unit $z$. The benefit is the derivative identity

$$
 Q(z(t))'=B(z',z)+B(z,z')=2B(z,z').
$$

If $z'=Az$ then a positive value of $Q$ would grow at least exponentially. We will also handle small errors in that equation. In Lean, `→L[ℝ]` denotes a continuous linear map. A form is represented by taking one input and returning a linear function of the other.

<details>
<summary>Lean 4 · The four requirements for instability · SymmetricConjecture2.lean 1259–1277</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1259-L1277)

```lean
/-! ## 9. Strict growth of a quadratic form for differences of nearby solutions -/

noncomputable section
open Filter Topology Set Real
namespace CSA
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ
structure Instability (A : E →L[ℝ] E) (B : Form E) (b : ℝ) : Prop where
  pos : 0 < b
  symm : ∀ x y, B x y = B y x
  witness : ∃ x, 0 < B x x
  grows : ∀ x, ‖x‖ = 1 → b * B x x < B x (A x)

omit [NormedSpace ℝ E] in
```

</details>

**Sources** · [The quadratic derivative](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1300-L1310) · [Bilinear bound](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Normed/Operator/Bilinear.lean#L66)

In the product rule for $B$, write $z_h=z(t+h)$ and $z=z(t)$. Add and subtract $B(z,z_h)$ before dividing by $h\ne0$.

$$
\begin{aligned}
 \frac{B(z_h,z_h)-B(z,z)}h
 &=\frac{B(z_h,z_h)-B(z,z_h)}h
   +\frac{B(z,z_h)-B(z,z)}h\\
 &=B\left(\frac{z_h-z}h,z_h\right)
   +B\left(z,\frac{z_h-z}h\right)\\
 &\longrightarrow B(z',z)+B(z,z')=2B(z,z').
\end{aligned}
$$

The last step uses continuity and symmetry. Likewise $Q(cz)=B(cz,cz)=cB(z,cz)=c^2B(z,z)=c^2Q(z)$. This scaling law will let us work first with unit directions and then with arbitrary differences.

<details>
<summary>Lean 4 · Scaling and derivative of a quadratic form · SymmetricConjecture2.lean 1300–1310</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1300-L1310)

```lean
theorem quad_smul (B : Form E) (r : ℝ) (x y : E) :
    B (r • x) (r • y) = r^2 * B x y := by
  simp [map_smul]; ring

theorem quad_deriv (B : Form E) (h : ∀ x y, B x y = B y x) {u : ℝ → E} {t : ℝ} {a : E}
    (hu : HasDerivAt u a t) :
    HasDerivAt (fun s => B (u s) (u s)) (2 * B (u t) a) t := by
  convert (B.hasFDerivAt.comp_hasDerivAt t hu).clm_apply hu using 1
  simp only [Function.comp_apply, h a (u t), two_mul]

variable [ProperSpace E]
```

</details>

## Separating the shared direction

**Sources** · [Elimination in the rank-one calculation](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1436-L1479) · [Covectors in Axler, chapter 3](https://linear.axler.net/)

Here $R$ will be a new scalar coordinate. All calculations take place on the slope vectors. We seek linear measurements $T_i$ such that applying $A$ before measuring simply multiplies measurement $i$ by $d_i$.

**Remove the shared term.** If $w=0$ use $R=0$. Otherwise choose $k$ with $w_k\ne0$, so $d_k=0$ and $k\ne j$. Set $Rz=z_k/w_k$. Then $Rw=1$ and

$$
 R(Az)=(d_k z_k+w_k L(z))/w_k=L(z).
$$

Define $T_i z=z_i-w_i Rz$. When $w\ne0$ this gives

$$
 T_i(Az)=d_i z_i+w_i L(z)-w_i L(z)=d_i z_i
 =d_i(z_i-w_i Rz)=d_i T_i z .
$$

For $w=0$ this follows directly from diagonality. If all $T_i z=0$, then $z=(Rz)w$. For such a nonzero $z$, $w\ne0$, $Rz\ne0$ and $R(Az)=L((Rz)w)=(Rz)L(w)$. Write $\ell=L(w)$. The coordinate vector $e_j$ supported at $j$ satisfies $R e_j=0$ and $T_i e_j$ equals one at $i=j$ and zero otherwise.

To check the last cancellation multiply $d_i w_i=0$ by $Rz$, giving $d_iw_i Rz=0$. Subtract that zero from $d_i z_i$ to get $d_i z_i-d_iw_iRz=d_i(z_i-w_i Rz)$. The command `linear_combination` supplies this exact multiplication. For the distinguished vector $e_j$, entry $j$ is one and every other entry is zero. When $w\ne0$, $k\ne j$ because $d_k=0$ and $d_j>0$, so $Re_j=(e_j)_k/w_k=0$. When $w=0$ the entire map $R$ vanishes. In either case $T_i e_j=(e_j)_i-w_i\cdot0=(e_j)_i$.

For a two-coordinate example, let $w=(2,0)$, $d_1=0$, $d_2=3$. For $z=(x,y)$ we have $Az=(2L(z),3y)$, $Rz=x/2$, $T_1z=x-2(x/2)=0$ and $T_2z=y-0(x/2)=y$. The shared term has disappeared from $T_2(Az)=3y$. The measurements $T_i$ miss the first axis but $R$ still detects it.

<details>
<summary>Lean 4 · Isolating the exceptional direction in rankOne · SymmetricConjecture2.lean 1436–1479</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1436-L1479)

```lean
theorem rankOne (A : Vec ι →L[ℝ] Vec ι) (w d : Vec ι) (L : Cov ι)
    (ha : ∀ z i, A z i = d i * z i + w i * L z) (he : ∀ i, d i * w i = 0)
    (j : ι) (hj : 0 < d j) : ∃ B b, Instability A B b := by
  classical
  let v : Vec ι := fun i => if i = j then 1 else 0
  have P : ∃ R : Cov ι, R v = 0 ∧ (w = 0 ∨ (R w = 1 ∧ ∀ z, R (A z) = L z)) := by
    by_cases hw : w = 0
    · exact ⟨0,rfl,Or.inl hw⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hw
    change w k ≠ 0 at hk
    have hd := (mul_eq_zero.mp (he k)).resolve_right hk
    have hkj : k ≠ j := by intro e; subst k; exact hj.ne hd.symm
    refine ⟨(w k)⁻¹ • (ContinuousLinearMap.proj k : Cov ι),?_,Or.inr ⟨?_,?_⟩⟩
    · simp [v,hkj]
    · simp [hk]
    · intro z
      change (w k)⁻¹ * A z k = _
      rw [ha,hd]; field_simp; ring
  obtain ⟨R,hv,hR⟩ := P
  let T := fun i => (ContinuousLinearMap.proj i : Cov ι) - w i • R
  have te (i : ι) (z : Vec ι) : T i z = z i - w i * R z := rfl
  apply triangular A T R d (L w) j hj
  · intro i z
    rw [te,te,ha]
    rcases hR with h|h
    · simp [h]
    · rw [h.2]
      linear_combination R z * he i
  · intro z hz hn
    have e : z = R z • w := by
      ext i
      have h := hz i
      rw [te,sub_eq_zero] at h
      rw [h,Pi.smul_apply,smul_eq_mul,mul_comm]
    have hw : w ≠ 0 := by intro h; rw [h,smul_zero] at e; contradiction
    refine ⟨fun h => hn (by rw [e,h,zero_smul]),?_⟩
    have eh : L z = R z * L w := by
      conv => lhs; rw [e]
      rw [map_smul,smul_eq_mul]
    rw [(hR.resolve_left hw).2,eh,mul_comm]
  · exact ⟨v,hv,fun i => by rw [te,hv,mul_zero,sub_zero]⟩
end CSA
end

```

</details>

## Making the test work in every direction

**Sources** · [Choosing the weights and computing growth](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1364-L1435) · [A uniform constant on a compact set](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1278-L1299)

The interval $(0,d_j)$ contains infinitely many different numbers, for instance $d_j/2,d_j/3,\ldots$. Removing the finite list of forbidden values still leaves a choice. The weights may have different signs. That is deliberate. It is the difference $B(z,Az)-bB(z,z)$ that we need to be strictly positive.

Choose $0<b<d_j$ different from $\ell$ and from all the finitely many $d_i$. For a positive scalar $M$ define

$$
 B(x,y)=M\sum_i(d_i-b)T_i x\,T_i y+(\ell-b)Rx\,Ry .
$$

This is symmetric and $B(e_j,e_j)=M(d_j-b)>0$. Substitution gives

$$
\begin{aligned}
 B(z,Az)-bB(z,z)
 &=M\sum_i(d_i-b)T_i z\,[T_i(Az)-bT_i z]\\
 &\quad +(\ell-b)Rz\,[R(Az)-bRz]\\
 &=M\underbrace{\sum_i((d_i-b)T_i z)^2}_{f(z)}
   +\underbrace{(\ell-b)Rz\,[R(Az)-bRz]}_{g(z)} .
\end{aligned}
$$

For each summand the calculation just used is

$$
\begin{aligned}
 &(d_i-b)T_i z\,T_i(Az)-b(d_i-b)(T_i z)^2\\
 &\quad=(d_i-b)T_i z\,[d_iT_i z-bT_i z]\\
 &\quad=(d_i-b)^2(T_i z)^2=((d_i-b)T_i z)^2 .
\end{aligned}
$$

For the term containing $R$, factoring out $(\ell-b)Rz$ gives $g(z)$. At $z=e_j$, only the $j$th term in $B(z,z)$ survives because $Re_j=0$. Its value is $M(d_j-b)1^2=M(d_j-b)>0$. If all the measurement terms vanish at a nonzero $z$, then $z=(Rz)w$. Consequently $R(Az)-bRz=(Rz)L(w)-bRz=(\ell-b)Rz$. This explains the second square in the next step.

If $f(z)=0$ each $T_i z=0$ because $d_i\ne b$. For a unit $z$ in this case $g(z)=(\ell-b)Rz(\ell-b)Rz=(\ell-b)^2(Rz)^2>0$. At every other point choose $M$ large enough that $Mf+g>0$, for instance larger than $(1-g)/f$. By continuity this works in a whole neighborhood of the point. A cover of a compact set by open neighborhoods has a finite subcover. Take the largest of the finitely many required positive constants. Increasing $M$ can only help because $f\ge0$. This is Lean's `dominate` argument.

The **unit sphere** in this calculation uses the norm on the space of slopes. It is compact in finite dimensions. At a point with $f=0$ choose $M=1$ because $g>0$ there. At a point with $f>0$ one may take $M=1+\max(0,(1-g)/f)$. Then $Mf+g>(1-g)+g=1$. At each point a strict inequality persists in a small open neighborhood because $f,g$ are continuous. These neighborhoods cover the sphere. If the finite subcover gives constants $M_1,\ldots,M_k$, the maximum $M$ satisfies

$$
 Mf(z)+g(z)=M_i f(z)+g(z)+(M-M_i)f(z)
 \ge M_i f(z)+g(z)>0
$$

in neighborhood $i$. The special choice at $f=0$ avoids dividing by zero, and this finite cover avoids assuming that $f$ is bounded away from zero.

<details>
<summary>Lean 4 · One constant for all directions · SymmetricConjecture2.lean 1278–1299</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1278-L1299)

```lean
theorem dominate {s : Set E} (hs : IsCompact s) {f g : E → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hn : ∀ x, 0 ≤ f x) (hp : ∀ x ∈ s, f x = 0 → 0 < g x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ s, 0 < C * f x + g x := by
  suffices H : ∀ᶠ c : ℝ in atTop, ∀ x ∈ s, 0 < c * f x + g x from
    ((eventually_gt_atTop 0).and H).exists
  apply hs.induction_on (p := fun u => ∀ᶠ c : ℝ in atTop, ∀ x ∈ u, 0 < c * f x + g x)
  · simp
  · intro s t st h
    exact h.mono fun c hc x hx => hc x (st hx)
  · intro s t h g
    exact (h.and g).mono fun _ hc x hx => hx.elim (hc.1 x) (hc.2 x)
  · intro x hx
    have H : ∃ c : ℝ, 0 < c * f x + g x := by
      rcases (hn x).eq_or_lt with h|h
      · exact ⟨0,by simpa using hp x hx h.symm⟩
      · exact ⟨(1-g x)/f x,by rw [div_mul_cancel₀ _ h.ne']; linarith⟩
    obtain ⟨c,hc⟩ := H
    refine ⟨{y | 0 < c * f y + g y},mem_nhdsWithin_of_mem_nhds
      (((continuous_const.mul hf).add hg).continuousAt.preimage_mem_nhds (lt_mem_nhds hc)),?_⟩
    filter_upwards [eventually_ge_atTop c] with a ha y hy
    exact lt_of_lt_of_le hy (add_le_add_right (mul_le_mul_of_nonneg_right ha (hn y)) _)

```

</details>

In `makeB` each square is implemented by a product of two evaluations. Thus `sqform R x y` gives $R(x)R(y)$ and interchanging $x,y$ leaves every summand fixed. At the chosen test vector only the $j$ term survives, giving $M(d_j-b)>0$. For any nonzero $z$, rescaling to $z/\|z\|$ and multiplying the resulting strict inequality by $\|z\|^2>0$ returns the inequality for $z$.

<details>
<summary>Lean 4 · The weighted form and the proof of strict growth · SymmetricConjecture2.lean 1364–1435</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1364-L1435)

```lean
/-! ## 10. An expanding quadratic form for a diagonal operator plus a rank-one term -/

noncomputable section
open Filter Topology Set Real
namespace CSA
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι]
abbrev Vec (ι : Type) := ι → ℝ
abbrev Cov (ι : Type) [Fintype ι] := Vec ι →L[ℝ] ℝ

def sqform (R : Cov ι) : Form (Vec ι) := R.smulRight R
def makeB (T : ι → Cov ι) (R : Cov ι) (d : Vec ι) (l b M : ℝ) : Form (Vec ι) :=
  M • (∑ i, (d i - b) • sqform (T i)) + (l-b) • sqform R

theorem makeB_eval (T : ι → Cov ι) (R : Cov ι) (d : Vec ι) (l b M : ℝ) (x y : Vec ι) :
    makeB T R d l b M x y =
      M * (∑ i, (d i - b) * (T i x * T i y)) + (l-b) * (R x * R y) := by
  simp [makeB,sqform]

theorem triangular [DecidableEq ι] (A : Vec ι →L[ℝ] Vec ι) (T : ι → Cov ι) (R : Cov ι)
    (d : Vec ι) (l : ℝ) (j : ι) (hd : 0 < d j)
    (ht : ∀ i z, T i (A z) = d i * T i z)
    (hr : ∀ z, (∀ i, T i z = 0) → z ≠ 0 → R z ≠ 0 ∧ R (A z) = l * R z)
    (hv : ∃ v, R v = 0 ∧ ∀ i, T i v = if i = j then 1 else 0) :
    ∃ B b, Instability A B b := by
  obtain ⟨b,⟨hb,hj⟩,hne⟩ := (Set.Ioo_infinite hd).exists_notMem_finite
    ((Set.finite_range d).insert l)
  have hl : l-b ≠ 0 := sub_ne_zero.mpr fun e => hne (Or.inl e.symm)
  have hi : ∀ i, d i-b ≠ 0 := fun i => sub_ne_zero.mpr fun e => hne (Or.inr ⟨i,e⟩)
  let f := fun z => ∑ i, ((d i-b) * T i z)^2
  let g := fun z => (l-b) * (R z * R (A z)) - b * ((l-b) * (R z * R z))
  have H : ∀ z ∈ Metric.sphere (0:Vec ι) 1, f z = 0 → 0 < g z := by
    intro z hz h
    have hn : z ≠ 0 := by intro e; simp [e] at hz
    have hT : ∀ i, T i z = 0 := by
      intro i
      have hh := Finset.single_le_sum (f := fun i => ((d i-b)*T i z)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      change _ ≤ f z at hh
      rw [h] at hh
      exact (mul_eq_zero.mp (by nlinarith : (d i-b) * T i z = 0)).resolve_left (hi i)
    obtain ⟨r,e⟩ := hr z hT hn
    unfold g
    rw [e]
    convert sq_pos_of_ne_zero (mul_ne_zero hl r) using 1
    ring
  obtain ⟨M,hM,h⟩ := dominate (isCompact_sphere _ _) (by unfold f; fun_prop : Continuous f)
    (by unfold g; fun_prop : Continuous g) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) H
  refine ⟨makeB T R d l b M,b,hb,?_,?_,?_⟩
  · intro x y
    rw [makeB_eval,makeB_eval]
    simp only [mul_comm (T _ y) (T _ x),mul_comm (R y) (R x)]
  · obtain ⟨v,hv,htv⟩ := hv
    refine ⟨v,?_⟩
    rw [makeB_eval]
    simpa [htv,hv] using (mul_pos hM (sub_pos.mpr hj))
  · intro z hz
    have hp := h z (by simpa using hz)
    have E : f z = (∑ i, (d i-b) * (T i z * T i (A z))) -
        b * ∑ i, (d i-b) * (T i z * T i z) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [ht]
      ring
    rw [E] at hp
    unfold g at hp
    rw [makeB_eval,makeB_eval]
    linarith

```

</details>

## The field is nonlinear and the prefix is moving

**Sources** · [strict differentiability](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Calculus/ContDiff/RCLike.lean#L68) · [bilinear operator bound](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Normed/Operator/Bilinear.lean#L66) · [Minimum on a compact set](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Topology/Order/Compact.lean#L270) · [Explicit error tolerance](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1311-L1339) · [Two-point estimate](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1340-L1362)

For $z\ne0$ put $r=\|z\|$ and $u=z/r$. Then $\|u\|=\|z\|/r=1$ and $Az=A(ru)=rAu$. Thus

$$
 B(z,Az)-bQ(z)
 =B(ru,rAu)-bB(ru,ru)
 =r^2[B(u,Au)-bQ(u)] .
$$

At zero the left side is zero. The function inside the brackets is continuous and positive on the compact unit sphere. Denote its minimum by $\eta>0$. The norm $\|B\|$ of a bilinear form bounds $|B(u,v)|$ for any pair of unit vectors. Applying the same rescaling to two potentially different nonzero inputs gives $|B(z,e)|\le\|B\|\|z\|\|e\|$, and if either is zero both sides vanish.

Returning to the original length, we get $B(z,Az)-bQ(z)\ge\eta\|z\|^2$ for arbitrary $z$, including zero. If $\|e\|\le\varepsilon\|z\|$, then

$$
 B(z,Az+e)-bQ(z)
 \ge \eta\|z\|^2-\|B\|\varepsilon\|z\|^2
 =(\eta-\|B\|\varepsilon)\|z\|^2 .
$$

Choose $\varepsilon=\eta/(\|B\|+1)$. Then

$$
 \eta-\|B\|\varepsilon=\frac{\eta(\|B\|+1)-\eta\|B\|}{\|B\|+1}
 =\frac{\eta}{\|B\|+1}>0.
$$

Continuous differentiability gives, for $y$ near $p$ and $v,\tilde v$ near $w$,

$$
 \|F(y,v)-F(y,\tilde v)-A(v-\tilde v)\|
 \le\varepsilon\|v-\tilde v\| .
$$

Indeed the derivative along their connecting segment differs from $A$ by at most $\varepsilon$ after the neighborhoods are made small. The common prefix cancels in the input difference $(y,v)-(y,\tilde v)=(0,v-\tilde v)$. Lean uses this two-point derivative bound, called **strict differentiability**.

For the actual paths, put $e=F(y,v)-F(y,\widetilde v)-A(v-\widetilde v)$, so $z'=Az+e$. On the product of the two input spaces the difference has norm
$\max(\|y-y\|,\|v-\widetilde v\|)=\max(0,\|z\|)=\|z\|$.
The derivative at $(p,w)$ applied to $(0,z)$ is precisely $Az$. Hence the bound uses $\|z\|$, even if the earlier tokens still have appreciable error. In particular

$$
\begin{aligned}
 Q'&=2B(z,Az+e)=2B(z,Az)+2B(z,e)\\
 &\ge2bQ+2\eta\|z\|^2-2|B(z,e)|\\
 &\ge2bQ+2(\eta-\|B\|\varepsilon)\|z\|^2\ge2bQ .
\end{aligned}
$$

The $Q\le0$ condition compares **pairs** of trajectories following the same prefix. It makes no claim that either trajectory individually has a negative value of $Q$.

<details>
<summary>Lean 4 · Stability under errors and the actual difference inequality · SymmetricConjecture2.lean 1311–1363</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1311-L1363)

```lean
theorem Instability.uniform {A : E →L[ℝ] E} {B : Form E} {b : ℝ} (h : Instability A B b) :
    ∃ ε > 0, ∀ z e, ‖e‖ ≤ ε * ‖z‖ → b * B z z ≤ B z (A z + e) := by
  obtain ⟨x,hx⟩ := h.witness
  have hn : x ≠ 0 := by intro e; simp [e] at hx
  let f := fun z => B z (A z) - b * B z z
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn
    ⟨‖x‖⁻¹ • x,by simp [ norm_smul,hn]⟩ hf.continuousOn
  have hp : 0 < f u := sub_pos.mpr (h.grows _ (by simpa [Metric.mem_sphere] using hu))
  refine ⟨f u / (‖B‖ + 1),by positivity,fun z e he => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  let r := ‖z‖⁻¹
  have H := hm (show r • z ∈ Metric.sphere (0:E) 1 by simp [r,norm_smul,hz])
  have H1 : f u * ‖z‖ ^ 2 ≤ B z (A z) - b * B z z := by
    change f u ≤ B (r • z) (A (r • z)) - b * B (r • z) (r • z) at H
    rw [map_smul A,quad_smul,quad_smul] at H
    unfold r at H
    field_simp [hz] at H
    linarith
  have H2 : ‖B z e‖ ≤ f u * ‖z‖ ^ 2 := by
    calc
      _ ≤ ‖B‖ * ‖z‖ * ‖e‖ := B.le_opNorm₂ _ _
      _ ≤ (‖B‖+1) * ‖z‖ * (f u / (‖B‖ + 1) * ‖z‖) := by gcongr; linarith
      _ = _ := by field_simp
  rw [map_add]
  rw [Real.norm_eq_abs] at H2
  linarith [(abs_le.mp H2).1]

def partialD (F : Y × E → E) (p : Y) (w : E) : E →L[ℝ] E :=
  (fderiv ℝ F (p,w)).comp (ContinuousLinearMap.inr ℝ Y E)

theorem Instability.localGrow {F : Y × E → E} {p : Y} {w : E} {B : Form E} {b : ℝ}
    (h : Instability (partialD F p w) B b) (hd : ContDiff ℝ 1 F) :
    ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 w, ∀ y ∈ U, ∀ a ∈ V, ∀ c ∈ V,
      b * B (a-c) (a-c) ≤ B (a-c) (F (y,a) - F (y,c)) := by
  obtain ⟨ε,hε,he⟩ := h.uniform
  have H := (hd.hasStrictFDerivAt (x := (p,w)) le_rfl).isLittleO.def hε
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp H
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (inter_mem hs ht)
  refine ⟨U,hU,V,hV,fun y hy a ha c hc => ?_⟩
  have h1 := hst (show ((y,a),(y,c)) ∈ s ×ˢ t from
    ⟨(hUV (show (y,a) ∈ U ×ˢ V from ⟨hy,ha⟩)).1,(hUV (show (y,c) ∈ U ×ˢ V from ⟨hy,hc⟩)).2⟩)
  let d := F (y,a) - F (y,c)
  have he' : ‖d - partialD F p w (a-c)‖ ≤ ε * ‖a-c‖ := by
    change ‖d - fderiv ℝ F (p,w) ((y,a)-(y,c))‖ ≤ ε * ‖(y,a)-(y,c)‖ at h1
    rw [show (y,a)-(y,c) = ((0:Y),a-c) by ext <;> simp, Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)] at h1
    exact h1
  simpa only [add_sub_cancel] using he _ _ he'

end CSA
end

```

</details>

Suppose two paths from time $T$ onward remain in these neighborhoods and their slopes have limits. Let $z=v-\tilde v$. Then $z'=F(y,v)-F(y,\tilde v)$ and

$$
 Q'=2B(z,z')=2B(z,Az+e)\ge2bQ .
$$

Since the two slopes converge, $z$ tends to their difference of limits. By continuity $Q(z)$ has a finite limit too and is eventually bounded. If $Q(z(T))>0$, apply `expRise` from Chapter 3 with $f(t)=Q(z(t))$ and $c=2b$. Its comparison function is $Q(z(T))e^{(2b/2)(t-T)}=Q(z(T))e^{b(t-T)}$. At a contact, $f'-B'\ge bB>0$ in the notation of that comparison. Thus $f$ would be unbounded, a contradiction. Therefore **all** differences of slopes at time $T$ in this family satisfy $Q\le0$. The two limit points need not agree.

## How a missing direction forces zero volume

**Sources** · [Tao, §1.6, Exercise 1.6.8](https://terrytao.wordpress.com/wp-content/uploads/2012/12/gsm-126-tao5-measure-book.pdf) · [Steinhaus for Haar measure](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/Haar/Basic.lean#L621) · [Hausdorff measure](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L532) · [its Haar property](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L960) · [Tao, §§1.2 and 1.4 on measure and measurable functions](https://terrytao.wordpress.com/wp-content/uploads/2012/12/gsm-126-tao5-measure-book.pdf) · [Null events in Lean](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/OuterMeasure/AE.lean#L73) · [Top-dimensional Hausdorff measure](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L960) · [Full-dimensional Hausdorff measure is Haar](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L958-L972)

A **complement** consists of the points outside a given set. Sets are **disjoint** if they share no points. A **sigma algebra** is a collection of allowed sets containing the whole space and closed under complements and countable unions. It is also closed under countable intersections since being in every set is equivalent to being outside the union of their complements. For a function $f$ the **preimage** of a set $B$ is $\{x:f(x)\in B\}$, the inputs whose output belongs to $B$. We need these notions because an assertion about almost all starting points must be stated in a way that permits measuring its exceptions.

A **countable union** collects points that belong to at least one set in a list. A **measurable set** belongs to the chosen sigma algebra. A **measure** assigns such sets nonnegative sizes, possibly infinite, gives the empty set size zero and adds sizes for disjoint countable unions. In Euclidean space we use the Borel sets, the smallest sigma algebra containing the open sets. A set is open when each point in it is the center of some ball of positive radius contained in the set. Closed sets are their complements. The **closure** of a set adds all its limit points. A function is measurable if preimages of measurable sets are measurable. Continuous maps between these spaces are measurable.

Ordinary volume is translation invariant. An **additive Haar measure** on a finite-dimensional real vector space is a nonzero translation-invariant volume, finite on compact sets and regular in the usual sense of approximation by open and compact sets. Such volumes agree up to a positive constant. Lean's `Leb` uses the full-dimensional **Hausdorff measure**. It measures size by covering a set with arbitrarily small pieces and adding powers of their diameters, with exponent the ambient dimension. It gives the same null sets as ordinary volume.

To see the role of dimension, a **diameter** is the supremum of distances between two points of a nonempty piece. Give the empty piece diameter zero. For exponent $d>0$, cover a set $S$ by countably many pieces $U_j$ of diameter at most $\delta$. Form $\sum_j\operatorname{diam}(U_j)^d$, take the infimum over these covers and then let $\delta$ decrease to zero. This defines Hausdorff size up to a conventional constant. For zero size, all that matters is the possibility of making these sums arbitrarily small at arbitrarily small scales. Taking $d$ equal to the ambient dimension gives a translation-invariant volume. We only need its null sets.

**Sources** · [Steinhaus in Tao, Exercise 1.6.8](https://terrytao.wordpress.com/wp-content/uploads/2012/12/gsm-126-tao5-measure-book.pdf#page=156) · [Closure argument and positive test vector](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1553-L1599) · [Haar version](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/Haar/Basic.lean#L621)

We use **Steinhaus' theorem**. For a measurable set $S$ of positive volume, its difference set $S-S=\{a-b:a,b\in S\}$ contains some ball around zero. To apply it in the ambient dimension, attach a real scalar $r$ to each unit path and record the pair $(r,v(T))$. This adds the dimension lost when passing from a vector to its direction. For the set $S$ of these pairs, the continuous function $D(r,z)=Q(z)$ is nonpositive on $S-S$. It is still nonpositive on differences of points of the closure by continuity. If the closure had positive volume, Steinhaus would force the differences to include $(0,\delta e_j)$ for sufficiently small $\delta>0$. But $Q(\delta e_j)=\delta^2 Q(e_j)>0$. The closure is null, hence so is $S$. We needed no assumption that the set of entire paths was measurable.

Why take the closure first? The record set is specified by whole paths and we have not proved that it is measurable. Any two points $a,b$ of its closure are limits of sequences $a_k,b_k$ of records, obtained for example by taking points at distances below $1/k$ for $k=1,2,\ldots$. Subtraction and $D$ are continuous. Thus

$$
 D(a-b)=\lim_{k\to\infty}D(a_k-b_k)\le0.
$$

The closure is closed and hence measurable. If its difference set contained a ball of radius $\rho>0$ about zero, take $\delta=\rho/2$. In the maximum norm
$\|(0,\delta e_j)\|=\max(0,\delta)=\delta<\rho$, yet

$$
 D(0,\delta e_j)=B(\delta e_j,\delta e_j)
 =\delta^2 M(d_j-b)>0 .
$$

This contradiction proves that the measurable closure is null. Any subset of a measurable null set has outer measure zero, meaning it is covered by measurable sets of arbitrarily small size. This is sufficient even before showing measurability of any particular exceptional event.

<details>
<summary>Lean 4 · Steinhaus on the closure and the positive direction · SymmetricConjecture2.lean 1553–1599</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1553-L1599)

```lean
/-! ## 12. Steinhaus' theorem and Lipschitz transport of null sets -/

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

abbrev Leb (ι : Type) [Fintype ι] : Measure (Pt ι) := μH[Module.finrank ℝ (Pt ι)]

theorem null_diff {S : Set (Pt ι)} {f : Pt ι → ℝ} (hf : Continuous f)
    (hs : ∀ a ∈ S, ∀ b ∈ S, f (a-b) ≤ 0) (hp : ∃ᶠ z in 𝓝 (0:Pt ι), 0 < f z) :
    Leb ι S = 0 := by
  apply measure_mono_null subset_closure
  by_contra hn
  have H := (Leb ι).sub_mem_nhds_zero_of_addHaar_pos _ isClosed_closure.measurableSet
    (pos_of_ne_zero hn)
  apply hp
  filter_upwards [H] with z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_sub.mp hz
  have P : closure (S ×ˢ S) ⊆ {p : Pt ι × Pt ι | f (p.1 - p.2) ≤ 0} :=
    closure_minimal (fun p h => hs p.1 h.1 p.2 h.2)
      (isClosed_le (hf.comp (continuous_fst.sub continuous_snd)) continuous_const)
  rw [closure_prod_eq] at P
  exact not_lt_of_ge (P (show (a,b) ∈ closure S ×ˢ closure S from ⟨ha,hb⟩))

theorem cone_null {S : Set (Pt ι)} {B : Form (Vec ι)}
    (hw : ∃ z, 0 < B z z)
    (h : ∀ a ∈ S, ∀ b ∈ S, B (a.2-b.2) (a.2-b.2) ≤ 0) : Leb ι S = 0 := by
  apply null_diff (f := fun z => B z.2 z.2) (by fun_prop) h
  obtain ⟨z,hz⟩ := hw
  have ht : Tendsto (fun r : ℝ => r • ((0:ℝ),z)) (𝓝[>] 0) (𝓝 (0:Pt ι)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.smul (continuous_const (y := ((0:ℝ),z))) |>.tendsto (0:ℝ)) (s := Ioi 0))
  intro e
  obtain ⟨r,he,hr⟩ := ((ht.eventually e).and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)).exists
  change (0:ℝ) < r at hr
  apply he
  change 0 < B (r • z) (r • z)
  rw [quad_smul]; positivity

```

</details>

## Returning to the starting vector

**Sources** · [trajectory estimate](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/ODE/Gronwall.lean#L198) · [Hausdorff measure and Lipschitz images](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L718) · [countable open subcover](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Topology/Bases.lean#L822) · [unions of null sets](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/OuterMeasure/Basic.lean#L113)

The comparison so far was made at time $T$. To undo the motion put $\bar x(s)=x(T-s)$ for $0\le s\le T$. By the chain rule $\bar x'(s)=-x'(T-s)$. The reversed equation has the same Lipschitz bound $K$. Grönwall gives

$$
 \|x(0)-\tilde x(0)\|
 =\|\bar x(T)-\bar{\tilde x}(T)\|
 \le e^{KT}\|x(T)-\tilde x(T)\|.
$$

In that inequality the two reversed paths see the same earlier list $y(T-s)$. Multiplying both velocities by $-1$ leaves the size of their difference unchanged. The starting values in reversed time are $x(T)$ and $\widetilde x(T)$, and the endpoints at $s=T$ are $x(0)$ and $\widetilde x(0)$. These substitutions give precisely the initial and final errors in the estimate, without assuming that arbitrary paths outside the unit sphere can be run backward.

<details>
<summary>Lean 4 · Reversing the fixed-prefix equation · SymmetricConjecture2.lean 1654–1688</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1654-L1688)

```lean
theorem backwards (N : Net ι) (hy : Prior y) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ x z, Row N y x → Row N y z →
      dist (x 0) (z 0) ≤ C * dist (x T) (z T) := by
  obtain ⟨K,hK⟩ := lipBall (N.vel_cd (κ := κ)) zero_le_one
  let v := fun t a => -N.vel (y (T-t),a)
  let s := fun _ : ℝ => Metric.closedBall (0:Pt ι) 1
  have H : ∀ t ∈ Ico 0 T, LipschitzOnWith K (v t) (s t) := by
    intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    have mem : ∀ a ∈ s t, (y (T-t),a) ∈ Metric.closedBall (0:Data ι κ) 1 := by
      intro a ha
      rw [Metric.mem_closedBall,dist_zero_right, Prod.norm_mk]
      exact max_le (hy.bd (sub_nonneg.mpr ht.2.le)) (by simpa [s,Metric.mem_closedBall] using ha)
    intro a ha b hb
    have hl := hK.dist_le_mul _ (mem _ ha) _ (mem _ hb)
    simpa [v,Prod.dist_eq,dist_nonneg] using hl
  let rev := fun (x : ℝ → Pt ι) t => x (T-t)
  have D : ∀ x, Row N y x → ∀ t ∈ Icc 0 T,
      HasDerivAt (rev x) (v t (rev x t)) t := by
    intro x h t ht
    simpa only [neg_smul,one_smul,rev,v,Function.comp_def] using
      (h.vector _ (sub_nonneg.mpr ht.2)).scomp t ((hasDerivAt_id' t).const_sub T)
  have mem : ∀ x, Row N y x → ∀ t ∈ Ico 0 T, rev x t ∈ s t := by
    intro x h t ht
    rw [show s t = Metric.closedBall 0 1 by rfl,Metric.mem_closedBall,dist_zero_right]
    exact (h.unit _ (sub_nonneg.mpr ht.2.le)).norm
  refine ⟨exp (K*T),exp_pos _,fun x z hx hz => ?_⟩
  have h := dist_le_of_trajectories_ODE_of_mem (f := rev x) (g := rev z) H
    (fun t ht => (D x hx _ ht).continuousAt.continuousWithinAt)
    (fun t ht => (D x hx _ (Ico_subset_Icc_self ht)).hasDerivWithinAt) (mem _ hx)
    (fun t ht => (D z hz _ ht).continuousAt.continuousWithinAt)
    (fun t ht => (D z hz _ (Ico_subset_Icc_self ht)).hasDerivWithinAt) (mem _ hz)
    le_rfl T (right_mem_Icc.mpr hT)
  simpa only [rev,sub_self,sub_zero,mul_comm] using h

```

</details>

A Lipschitz map between finite-dimensional real normed spaces of the same dimension takes sets of zero volume to sets of zero volume. In the covering definition each diameter grows by at most the Lipschitz constant, so the sum of its $d$th powers grows by at most that constant to the power $d$. Suppose two outputs of a map $g$ differ by at most a constant times the distance between the corresponding values of another map $f$. Equal $f$ values force equal $g$ values. Thus one may choose a representative input for each value of $f$, use it to define a Lipschitz map from $f$ values to $g$ values, and transfer nullity. This is `null_transfer`.

**Sources** · [Pulling back a null set](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1600-L1624) · [Lipschitz image inequality](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L718)

Write $S$ for the family of paths with their scalar, $f$ for the record at $T$ and $g$ for the raw start. If $f(a)=f(b)$, then
$\|g(a)-g(b)\|\le C\|f(a)-f(b)\|=C\cdot0=0$.
Choose $k(u)\in S$ with $f(k(u))=u$ for every $u\in f(S)$. Let $H(u)=g(k(u))$. For $u,v\in f(S)$,

$$
 \|H(u)-H(v)\|\le C\|f(k(u))-f(k(v))\|=C\|u-v\|.
$$

Also $H(f(a))=g(a)$ for $a\in S$, since $f(k(f(a)))=f(a)$. Thus $g(S)\subseteq H(f(S))$. Apply the diameter bound to covers of $f(S)$ intersected with this domain. If the sum for such a cover is at most $\varepsilon/(C^d+1)$ then the sum for the image is at most $C^d\varepsilon/(C^d+1)<\varepsilon$. This explains why a map defined only on actual records suffices.

<details>
<summary>Lean 4 · A Lipschitz map defined only on a set of outputs · SymmetricConjecture2.lean 1600–1624</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1600-L1624)

```lean
theorem null_transfer {W : Type} [Nonempty W] {S : Set W} {f g : W → Pt ι}
    (h : Leb ι (f '' S) = 0) {C : ℝ} (hc : 0 ≤ C)
    (hl : ∀ a ∈ S, ∀ b ∈ S, dist (g a) (g b) ≤ C * dist (f a) (f b)) :
    Leb ι (g '' S) = 0 := by
  let k := Function.invFunOn f S
  let u := g ∘ k
  have inv : ∀ z ∈ f '' S, k z ∈ S ∧ f (k z) = z := fun _ hz => Function.invFunOn_pos hz
  have lip : LipschitzOnWith ⟨C,hc⟩ u (f '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have H := hl _ (inv x hx).1 _ (inv y hy).1
    rw [(inv x hx).2,(inv y hy).2] at H
    exact H
  have sub : g '' S ⊆ u '' (f '' S) := by
    rintro _ ⟨a,ha,rfl⟩
    have hf : f a ∈ f '' S := mem_image_of_mem f ha
    refine ⟨f a,hf,dist_le_zero.mp ?_⟩
    have H := hl _ (inv _ hf).1 _ ha
    rw [(inv _ hf).2,dist_self,mul_zero] at H
    exact H
  apply measure_mono_null sub
  apply le_zero_iff.mp
  apply le_trans (lip.hausdorffMeasure_image_le (by positivity))
  rw [show μH[Module.finrank ℝ (Pt ι)] (f '' S) = 0 from h,mul_zero]

```

</details>

Restrict $(r,v(T))$ for now to a maximum-norm ball of positive integer radius $m$. Let $D$ be the maximum of $|r-\tilde r|$ and $\|v(T)-\tilde v(T)\|$. The inverse chart `south` has Lipschitz constant $K_m$ there. Since the initial unit vector has maximum norm at most one, the raw starts satisfy

$$
\begin{aligned}
 \|rx(0)-\tilde r\tilde x(0)\|
 &=\|r(x(0)-\tilde x(0))+(r-\tilde r)\tilde x(0)\|\\
 &\le |r|e^{KT} K_m\|v(T)-\tilde v(T)\|+|r-\tilde r|\\
 &\le (m e^{KT}K_m+1)D.
\end{aligned}
$$

Thus these starts have zero volume. Taking the union over positive integers $m$ removes the size restriction. A countable union of null sets is null because its measure is at most the sum of their zero measures.

For the second line of the estimate above, expand the vector inside the norm as
$r x(0)-r\widetilde x(0)+r\widetilde x(0)-\widetilde r\widetilde x(0)$. The middle terms cancel. The triangle inequality and scaling give at most $|r|\|x(0)-\widetilde x(0)\|+|r-\widetilde r|\|\widetilde x(0)\|$. Apply the backward estimate and substitute $x(T)=\operatorname{south}(v(T))$. On this bounded ball the derivative bound from Chapter 2 gives the constant $K_m$. We have $|r|\le m$, $\|\widetilde x(0)\|\le1$, and both differences in the definition of $D$ are at most $D$. Hence $m e^{KT} K_m D+D=(m e^{KT}K_m+1)D$.

<details>
<summary>Lean 4 · Carrying the null set back through the chart and the flow · SymmetricConjecture2.lean 1689–1734</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1689-L1734)

```lean
abbrev Lift (ι : Type) := ℝ × (ℝ → Pt ι)
def start (a : Lift ι) : Pt ι := a.1 • a.2 0
def readout (T : ℝ) (a : Lift ι) : Pt ι := (a.1,slope (a.2 T))

theorem pullback (N : Net ι) (hy : Prior y) {T : ℝ} (hT : 0 ≤ T)
    {S : Set (Lift ι)} (hs : ∀ a ∈ S, Row N y a.2 ∧ (a.2 T).1 < 0)
    (h : Leb ι (readout T '' S) = 0) : Leb ι (start '' S) = 0 := by
  let U := fun n : ℕ => {a ∈ S | ‖readout T a‖ ≤ (n:ℝ)}
  have sub : start '' S ⊆ ⋃ n, start '' U n := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨n,hn⟩ := exists_nat_gt ‖readout T a‖
    exact mem_iUnion.mpr ⟨n,a,⟨ha,hn.le⟩,rfl⟩
  apply measure_mono_null sub
  apply measure_iUnion_null
  intro n
  obtain ⟨C,hC,hc⟩ := backwards N hy hT
  obtain ⟨K,hK⟩ := lipBall (@south_cd ι _) (Nat.cast_nonneg (α := ℝ) n)
  have hm : ∀ a ∈ U n, slope (a.2 T) ∈ Metric.closedBall 0 (n:ℝ) := by
    intro a ha
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (le_max_right _ _).trans ha.2
  have h0 := measure_mono_null (Set.image_mono (show U n ⊆ S from fun _ hu => hu.1)) h
  apply null_transfer h0 (C := (n:ℝ) * (C * K) + 1) (by positivity)
  intro a ha b hb
  obtain ⟨ra,na⟩ := hs _ ha.1
  obtain ⟨rb,nb⟩ := hs _ hb.1
  have he := hK.dist_le_mul _ (hm _ ha) _ (hm _ hb)
  rw [(chart_inv (ra.unit _ hT) na).2,(chart_inv (rb.unit _ hT) nb).2] at he
  let d := dist (readout T a) (readout T b)
  have h1 : dist (a.2 0) (b.2 0) ≤ C * K * d :=
    (hc _ _ ra rb).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
        (le_max_right _ _) K.coe_nonneg)) hC.le)
  calc
    _ ≤ dist (a.1 • a.2 0) (a.1 • b.2 0) + dist (a.1 • b.2 0) (b.1 • b.2 0) := dist_triangle _ _ _
    _ ≤ (n:ℝ) * (C * K * d) + d * 1 := by
      rw [dist_smul₀,dist_eq_norm_sub (a.1 • b.2 0),← sub_smul,norm_smul]
      exact add_le_add (mul_le_mul ((le_max_left _ _).trans ha.2) h1 dist_nonneg (by positivity))
        (mul_le_mul (show ‖a.1-b.1‖ ≤ d by rw [← dist_eq_norm_sub]; exact le_max_left _ _)
          (rb.unit _ le_rfl).norm (norm_nonneg _) dist_nonneg)
    _ = _ := by unfold d; ring

end CSA
end

```

</details>

To apply this pullback, `patch_null` takes two trapped paths. Their slopes converge, so their difference $z$ converges. Continuity then makes $B(z,z)$ converge and hence bounded on a tail. A positive value at $T$ would imply growth by the derivative estimate $2B(z,\dot z)\ge2bB(z,z)$ with $2b>0$. This is precisely the forbidden difference used in the volume test.

<details>
<summary>Lean 4 · Applying the growth test to every pair trapped in one patch · SymmetricConjecture2.lean 1735–1779</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1735-L1779)

```lean
/-! ## 14. Countably many neighborhoods and exceptional sets for one row -/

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

def Patch (N : Net ι) (U : Set (κ → Pt ι)) (V : Set (Vec ι)) : Prop :=
  ∃ (B : Form (Vec ι)) (b : ℝ), 0 < b ∧ (∀ x y, B x y = B y x) ∧ (∃ z, 0 < B z z) ∧
    ∀ y ∈ U, ∀ a ∈ V, ∀ c ∈ V, b * B (a-c) (a-c) ≤ B (a-c) (N.field (y,a) - N.field (y,c))

def trapped (N : Net ι) (y : ℝ → κ → Pt ι) (U : Set (κ → Pt ι)) (V : Set (Vec ι))
    (T : ℝ) : Set (Lift ι) :=
  {a | Row N y a.2 ∧ (∃ w, Tendsto (fun t => slope (a.2 t)) atTop (𝓝 w)) ∧
    ∀ t ≥ T, y t ∈ U ∧ (a.2 t).1 < 0 ∧ slope (a.2 t) ∈ V}

theorem patch_null (hy : Prior y) {U : Set (κ → Pt ι)} {V : Set (Vec ι)} (h : Patch N U V)
    {T : ℝ} (hT : 0 ≤ T) : Leb ι (start '' trapped N y U V T) = 0 := by
  apply pullback N hy hT (fun _ ha => ⟨ha.1,(ha.2.2 T le_rfl).2.1⟩)
  obtain ⟨B,b,hb,hs,hw,hg⟩ := h
  apply cone_null hw
  rintro _ ⟨a,⟨ra,⟨wa,la⟩,ha⟩,rfl⟩ _ ⟨c,⟨rc,⟨wc,lc⟩,hc⟩,rfl⟩
  let z := fun t => slope (a.2 t) - slope (c.2 t)
  let d := fun t => N.field (y t,slope (a.2 t)) - N.field (y t,slope (c.2 t))
  have hl : Tendsto (fun t => B (z t) (z t)) atTop (𝓝 (B (wa-wc) (wa-wc))) :=
    (show Continuous (fun x => B x x) by fun_prop).continuousAt.tendsto.comp (la.sub lc)
  have bd : Bdd (fun t => B (z t) (z t)) :=
    ⟨_,hl.abs.eventually_le_const (lt_add_one _)⟩
  by_contra! hpos
  apply expRise bd (d := fun t => 2 * B (z t) (d t)) (T := T)
    (mul_pos (by norm_num : (0:ℝ) < 2) hb) hpos
  · intro t ht
    exact quad_deriv B hs ((ra.chart t (hT.trans ht) (ha t ht).2.1).sub
      (rc.chart t (hT.trans ht) (hc t ht).2.1))
  · intro t ht _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg _ (ha t ht).1 _ (ha t ht).2.2 _ (hc t ht).2.2) (by norm_num)

```

</details>

## Covering all possible limiting points

**Sources** · [Countable subcover](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Topology/Bases.lean#L822) · [Countable unions of null sets](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/OuterMeasure/Basic.lean#L113) · [From a single patch to a full row](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1735-L1820)

A **patch** is a pair of open neighborhoods chosen so that the growth inequality holds whenever the common prefix is in the first and both slopes are in the second. A record is trapped from $T$ if its path has a limiting slope, has negative first coordinate from $T$ on, and stays in the indicated neighborhoods at every such time. All pairs from one trapped set therefore satisfy the quadratic inequality. This is the precise family to which we just applied Steinhaus, time reversal and the null-set estimate.

**Why countability matters.** A line is an uncountable union of single points. Every point has zero length, and the line does not. We must avoid taking one unrelated null set for every possible equilibrium. Each equilibrium has an open slope neighborhood with the growth test just proved and a corresponding neighborhood of $p$. Euclidean space has a countable base of balls with rational centers and radii. For every such ball lying in one of the slope neighborhoods choose one containing neighborhood. Every covered point lies in at least one such ball. This selects countably many neighborhoods covering all the equilibria. For a path converging to one of them the prefix and slope remain in the corresponding neighborhoods from some integer $T$ onward. Taking the union over these neighborhoods and integer times is countable.

A rational number is a quotient of integers with nonzero denominator. Such numbers can be listed by increasing sum of the absolute numerator and positive denominator, allowing repetitions. Between any two different reals there is a rational number. Approximating each coordinate by such numbers gives a countable supply of centers with a center arbitrarily close to any chosen point. If an open neighborhood contains a ball of radius $\rho$ around $x$, take one such center within $\rho/4$ of $x$ and a rational radius between $\rho/4$ and $\rho/2$. Its ball contains $x$. Every point in it lies at distance at most $\rho/4+\rho/2=3\rho/4<\rho$ from $x$. This proves the claimed covering property.

Number the selected patches by $k$ and the integer starting times by $l$. Denote by $E_{k,l}$ the raw starts trapped in patch $k$ after time $l$. A list of pairs $(k,l)$ can be obtained by increasing $k+l$. Every failure of goodness belongs to at least one such set by Chapter 4 and convergence of the earlier rows. Consequently the size of the failure set is at most

$$
 \mu\!\left(\bigcup_k\bigcup_l E_{k,l}\right)
 \le\sum_k\sum_l\mu(E_{k,l})=\sum_k\sum_l0=0 .
$$

Here $\mu$ denotes the raw volume. The inequality is countable subadditivity, which follows for measurable sets by deleting earlier overlaps before adding their sizes. The outer-measure version also applies to the null subsets used above.

<details>
<summary>Lean 4 · Countably many possibilities and the one-row theorem · SymmetricConjecture2.lean 1780–1820</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1780-L1820)

```lean
variable [Nonempty κ]
theorem cover_rest (N : Net ι) (κ : Type) [Fintype κ] [Nonempty κ] :
    ∃ (U : {w // Rest κ N w} → Set (κ → Pt ι)) (V : {w // Rest κ N w} → Set (Vec ι)),
      ∀ i, Patch N (U i) (V i) ∧ U i ∈ 𝓝 north ∧ IsOpen (V i) ∧ i.val ∈ V i := by
  suffices H : ∀ i : {w // Rest κ N w}, ∃ U V, Patch N (κ := κ) U V ∧
      U ∈ 𝓝 north ∧ IsOpen V ∧ i.val ∈ V by
    choose U V h using H
    exact ⟨U,V,h⟩
  intro i
  obtain ⟨B,b,h⟩ := saddle i.property
  obtain ⟨U,hU,V,hV,g⟩ := h.localGrow (N.field_cd.of_le (by simp))
  refine ⟨U,interior V,⟨B,b,h.pos,h.symm,h.witness,?_⟩,hU,isOpen_interior,mem_interior_iff_mem_nhds.mpr hV⟩
  exact fun a ha x hx z hz => g a ha x (interior_subset hx) z (interior_subset hz)

/-- For each fixed good prefix, outside one null cone of raw initial vectors,
every unit solution of this row converges exponentially to the same pole. -/
theorem one_more (N : Net ι) (hy : Prior y) :
    ∀ᵐ u ∂Leb ι, ∀ x, Row N y x → ∀ r : ℝ, r • x 0 = u → Good x := by
  obtain ⟨U,V,h⟩ := cover_rest N κ
  obtain ⟨J,cJ,hJ⟩ := TopologicalSpace.isOpen_iUnion_countable V (fun i => (h i).2.2.1)
  have P : ∀ᵐ u ∂Leb ι, ∀ i ∈ J, ∀ n : ℕ, u ∉ start '' trapped N y (U i) (V i) n := by
    apply (ae_ball_iff cJ).mpr
    intro i _
    apply ae_all_iff.mpr
    intro n
    exact ae_iff.mpr (by simpa only [not_not,setOf_mem_eq] using patch_null hy (h i).1 (Nat.cast_nonneg (α := ℝ) n))
  filter_upwards [P] with u hu x hx r hr
  rcases hx.classify hy with g|⟨hn,w,hw,hl⟩
  · exact g
  have hw' : w ∈ ⋃ i ∈ J, V i := by
    rw [hJ]
    exact mem_iUnion.mpr ⟨⟨w,hw⟩,(h ⟨w,hw⟩).2.2.2⟩
  obtain ⟨i,hi,hwv⟩ := mem_iUnion₂.mp hw'
  have e := (hy.lim.eventually (h i).2.1).and (hn.and
    (hl.eventually ((h i).2.2.1.mem_nhds hwv)))
  obtain ⟨t,ht⟩ := eventually_atTop.mp e
  obtain ⟨n,hnt⟩ := exists_nat_gt t
  exact (hu i hi n ⟨(r,x),⟨hx,⟨w,hl⟩,fun _ ha => ht _ (hnt.le.trans ha)⟩,hr⟩).elim
end CSA
end

```

</details>

We have proved `one_more`. For each **fixed** good prefix, outside a null set of raw vectors $a$, every unit solution with $a=r x(0)$ for some real $r$ is good. This formulation lets us vary a single token in the next chapter.

---

[All chapters](README.md) · [Previous](04-limits.md) · [Next](06-consensus.md) · [Printable guide](consensus-guide.pdf)
