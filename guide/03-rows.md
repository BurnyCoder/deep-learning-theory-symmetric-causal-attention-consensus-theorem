[All chapters](README.md) · [Previous](02-flow.md) · [Next](04-limits.md) · [Printable guide](consensus-guide.pdf)

# Making the first direction visible

## A reflection chosen once

**Sources** · [Reflection in a line, whose negative gives this hyperplane reflection](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/InnerProductSpace/Projection/Reflection.lean#L100) · [Reflection formula](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2076-L2104) · [Leading projection and its norm](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2105-L2182)

The eigenbasis has put the whole leading space into a convenient set of coordinates. We still have a choice of direction within that space. Let $e=(1,0,\ldots,0)$ and temporarily let $P$ denote the operation `lead` in these coordinates. If the projection of the first start is zero then there is no preferred direction. Chapter 6 shows why we may leave those starts out of the probability argument. Here we work with a nonzero projection.

In eigenbasis coordinates the first token need not point along a coordinate axis. Write $a$ for its leading projection and assume $a\ne0$. For this reflection use Euclidean lengths throughout. Let $r=\|a\|_2=\sqrt{\langle a,a\rangle}$, $b=re$, $w=a-b$. The **reflection** $M$ reverses the part along $w$ and leaves its perpendicular part fixed. For $w=0$ take $M=I$. Otherwise set $d_w=\langle w,w\rangle>0$, $t_x=2\langle w,x\rangle/d_w$, $Mx=x-t_xw$. Lean's convention $0/0=0$ also gives the identity in this formula at $w=0$.

When $w\ne0$, its unit direction is $w/\sqrt{d_w}$. The projection of $x$ onto that direction is

$$
 \left\langle \frac w{\sqrt{d_w}},x\right\rangle
             \frac w{\sqrt{d_w}}
 =\frac{\langle w,x\rangle}{\sqrt{d_w}\sqrt{d_w}}\,w
 =\frac{\langle w,x\rangle}{d_w}w .
$$

Subtracting this once removes the projection. Subtracting it twice reverses it. If $x$ is already perpendicular to $w$, the subtracted vector is zero. For scalars $c,d$, distribute and divide term by term,

$$
\begin{aligned}
 t_{cx+dy}
 &=\frac{2(c\langle w,x\rangle+d\langle w,y\rangle)}{d_w}
  =c\frac{2\langle w,x\rangle}{d_w}+d\frac{2\langle w,y\rangle}{d_w}
  =ct_x+dt_y,\\
 M(cx+dy)&=cx+dy-(ct_x+dt_y)w\\
 &=c(x-t_xw)+d(y-t_yw)=cMx+dMy.
\end{aligned}
$$

This proves linearity. Since $\langle w,Mx\rangle=\langle w,x\rangle-t_xd_w=-\langle w,x\rangle$, $t_{Mx}=-t_x$ and $M(Mx)=x-t_xw+t_xw=x$. Also

$$
\begin{aligned}
\langle Mx,My\rangle
 &=\langle x,y\rangle-t_x\langle w,y\rangle-t_y\langle w,x\rangle+t_xt_y d_w\\
 &=\langle x,y\rangle-t_xt_y d_w/2-t_yt_xd_w/2+t_xt_yd_w\\
 &=\langle x,y\rangle.
\end{aligned}
$$

<details>
<summary>Lean 4 · Constructing the reflection · SymmetricConjecture2.lean 2076–2104</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2076-L2104)

```lean
def mirror (w : Pt ι) : Pt ι →L[ℝ] Pt ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => x - (2 * ip w x / ip w w) • w
    map_add' := by
      intro x y
      have h : ip w (x+y) = ip w x + ip w y := by
        simp [ip,mul_add,Finset.sum_add_distrib]; ring
      rw [h,mul_add,add_div,add_smul]; abel
    map_smul' := by
      intro c x
      simp only [RingHom.id_apply,ip_smul',smul_sub,smul_smul]
      congr 2
      ring }
theorem mirror_apply (w x : Pt ι) :
    mirror w x = x - (2 * ip w x / ip w w) • w := rfl
theorem mirror_twice (w x : Pt ι) : mirror w (mirror w x) = x := by
  by_cases h : w = 0
  · simp [mirror_apply,h]
  have hw := (ip_pos h).ne'
  rw [mirror_apply,mirror_apply,ip_sub',ip_smul',div_mul_cancel₀ _ hw,
    show ip w x - 2*ip w x = -ip w x by ring,mul_neg,neg_div,neg_smul]
  abel
theorem mirror_ip (w x y : Pt ι) : ip (mirror w x) (mirror w y) = ip x y := by
  by_cases h : w = 0
  · simp [mirror_apply,h]
  have hw := (ip_pos h).ne'
  rw [mirror_apply,mirror_apply,ip_sub,ip_sub',ip_smul',ip_smul,ip_sub',ip_smul',ip_sym x w]
  field_simp; ring

```

</details>

We have $\langle w,w\rangle=\|a\|^2-2\langle a,b\rangle+\|b\|^2=2(\|a\|^2-\langle b,a\rangle)=2\langle w,a\rangle$. Thus $t_a=1$ for $w\ne0$ and $Ma=a-w=b$. For $w=0$, $a=b$ already. Applying $M$ again gives $a=rMe$, hence $Me=a/r$.

The vector $w$ belongs to the leading space. Thus $Pw=w$, $\langle w,Px\rangle=\langle w,x\rangle$ and $P(Mx)=Px-t_x w=M(Px)$. Also $Vw=\lambda w$ and $\langle w,Vx\rangle=\langle Vw,x\rangle=\lambda\langle w,x\rangle$. So $M(Vx)=Vx-\lambda t_xw=V(Mx)$. We now suppress the hat on the diagonal value map.

Here $d_w=2\langle w,a\rangle$ because $\|b\|=\|re\|=r\|e\|=r=\|a\|$ and $\langle a,b\rangle=\langle b,a\rangle$. The two commutations use

$$
\begin{aligned}
 t_{Px}&=2\langle w,Px\rangle/d_w
       =2\langle w,x\rangle/d_w=t_x,\\
 t_{Vx}&=2\langle w,Vx\rangle/d_w
       =2\lambda\langle w,x\rangle/d_w=\lambda t_x,\\
 V(Mx)&=V(x-t_xw)=Vx-t_xVw=Vx-t_x\lambda w.
\end{aligned}
$$

The first identity uses $x-Px$ perpendicular to $w\in L$. In the second the symmetry of $V$ lets us move $V$ to the first argument. When $w=0$ both commutations hold because $M=I$. In particular $P(Mx_1(0))=M(Px_1(0))=Ma=re$, so the new first coordinate is positive and all other leading coordinates vanish. This is the initial condition `Oriented` used later.

<details>
<summary>Lean 4 · Aligning the projected first token and undoing the alignment · SymmetricConjecture2.lean 2105–2182</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2105-L2182)

```lean
def value (N : Net ι) (x : Pt ι) : Pt ι := (N.lam * x.1,fun i => N.μ i * x.2 i)
def lead (N : Net ι) (x : Pt ι) : Pt ι := (x.1,fun i => if N.μ i = N.lam then x.2 i else 0)
def TopVec (N : Net ι) (w : Pt ι) := ∀ i, N.μ i ≠ N.lam → w.2 i = 0
def radius (x : Pt ι) := √(ip x x)
def target (N : Net ι) (x : Pt ι) := (radius (lead N x))⁻¹ • lead N x
def axis (N : Net ι) (x : Pt ι) := lead N x - radius (lead N x) • pole
theorem axis_top (N : Net ι) (x : Pt ι) : TopVec N (axis N x) := by
  intro i hi; simp [axis,lead,pole,hi]
theorem lead_ip (N : Net ι) (x : Pt ι) {w : Pt ι} (hw : TopVec N w) :
    ip w (lead N x) = ip w x := by
  unfold ip; congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : N.μ i = N.lam
  · simp [lead,h]
  · simp [hw _ h]
theorem mirror_lead (N : Net ι) (x : Pt ι) {w : Pt ι} (hw : TopVec N w) :
    lead N (mirror w x) = mirror w (lead N x) := by
  rw [mirror_apply,mirror_apply,lead_ip N x hw]
  ext i
  · rfl
  · by_cases h : N.μ i = N.lam
    · simp [lead,h]
    · simp [lead,h,hw _ h]
theorem ip_pole (x : Pt ι) : ip pole x = x.1 := by simp [ip,pole]
theorem reflect_lead (N : Net ι) (x : Pt ι) :
    mirror (axis N x) (lead N x) = radius (lead N x) • pole := by
  let z := lead N x
  let v : Pt ι := radius z • pole
  have eq : ip v v = ip z z := by
    unfold v
    rw [ip_smul,ip_smul',ip_pole,show (pole : Pt ι).1 = 1 from rfl, mul_one,← sq]
    exact Real.sq_sqrt (by rw [ip_self]; positivity)
  change mirror (z-v) z = v
  by_cases h : z-v = 0
  · simp [mirror_apply,sub_eq_zero.mp h]
  have he : 2 * ip (z-v) z = ip (z-v) (z-v) := by
    rw [ip_sub,ip_sub,ip_sub',ip_sub',eq,ip_sym z v]; ring
  rw [mirror_apply,he,div_self (ip_pos h).ne',one_smul,sub_sub_cancel]

theorem oriented (N : Net ι) (x : Pt ι) (h : lead N x ≠ 0) :
    Oriented N (mirror (axis N x) x) := by
  have e := (mirror_lead N x (axis_top N x)).trans (reflect_lead N x)
  constructor
  · have H := congrArg Prod.fst e
    simpa [lead,pole] using (show 0 < (lead N (mirror (axis N x) x)).1 by
      rw [H]; simpa [pole,radius] using Real.sqrt_pos.mpr (ip_pos h))
  · intro i hi
    simpa [lead,pole,hi] using congrArg (fun z => z.2 i) e
theorem reflect_pole (N : Net ι) (x : Pt ι) (h : lead N x ≠ 0) :
    mirror (axis N x) pole = target N x := by
  unfold target
  have hn : radius (lead N x) ≠ 0 := (Real.sqrt_pos.mpr (ip_pos h)).ne'
  have e := congrArg (mirror (axis N x)) (reflect_lead N x)
  rw [mirror_twice,map_smul] at e
  conv => rhs; arg 2; rw [e]
  rw [inv_smul_smul₀ hn]

theorem mirror_value (N : Net ι) (x : Pt ι) {w : Pt ι} (hw : TopVec N w) :
    value N (mirror w x) = mirror w (value N x) := by
  have e : ip w (value N x) = N.lam * ip w x := by
    simp only [value,ip,mul_add,Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      by_cases h : N.μ i = N.lam
      · rw [h]; ring
      · simp [hw _ h]
  rw [mirror_apply,mirror_apply,e]
  ext i
  · simp only [value,Prod.fst_sub,Prod.smul_fst,smul_eq_mul]; ring
  · by_cases h : N.μ i = N.lam
    · simp [value,h]; ring
    · simp [value,hw _ h]
end CSA
end

```

</details>

## Changing the coordinates of the entire motion

**Sources** · [Score and field under reflection](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2183-L2252) · [Original coordinate conversion](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L3006-L3042)

A change of direction affects both arguments of the score. Leaving the original score formula untouched after moving the tokens would generally give different weights. We use $M^2x=M(Mx)=x$, proved above.

The score must be transformed as well. Define $\tilde s(x,y)=s(Mx,My)$. Then $\tilde s(Mx,My)=s(M^2x,M^2y)=s(x,y)$. Every exponential, denominator and weight is unchanged. For the new pull $\tilde h=\sum_j p_j V Mx_j=\sum_j p_j M Vx_j=Mh$, and the new velocity is

$$
 \tilde h-\langle Mx,\tilde h\rangle Mx
 =Mh-\langle Mx,Mh\rangle Mx=M(h-\langle x,h\rangle x).
$$

We choose $M$ using time zero and keep it fixed, so $(Mx)'=Mx'$ with no extra derivative. This detail will matter again when we let the current token's initial value vary.

For instance with three visible tokens put $\widetilde w_{ij}=\exp(\widetilde s(Mx_i,Mx_j))$. For each visible $j$, the equality of scores gives $\widetilde w_{ij}=w_{ij}$. Thus $\widetilde D_i=\sum_{j\le i}\widetilde w_{ij}=\sum_{j\le i} w_{ij}=D_i$ and $\widetilde p_{ij}=\widetilde w_{ij}/\widetilde D_i=w_{ij}/D_i=p_{ij}$. No symmetry of the score is used. Because $M$ preserves the dot product it also preserves the unit constraint, $\|Mx\|_2^2=\langle Mx,Mx\rangle=\langle x,x\rangle=1$. The inverse is the same map $M$.

<details>
<summary>Lean 4 · Transforming the scores, pulls, velocities and paths · SymmetricConjecture2.lean 2183–2252</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2183-L2252)

```lean
/-! ## 18. Equivariance of the equation under the change of frame -/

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

def turn (N : Net ι) (w : Pt ι) : Net ι where
  lam := N.lam
  pos := N.pos
  μ := N.μ
  le := N.le
  top := N.top
  score a := N.score (mirror w a.1,mirror w a.2)
  smooth := by fun_prop

def meanVel (N : Net ι) (a : Data ι κ) : Pt ι :=
  N.q a • value N a.2 + ∑ j, N.p j a • value N (a.1 j)
theorem meanVel_eq (N : Net ι) (a : Data ι κ) :
    meanVel N a = (N.U a,fun i => N.Z i a) := by
  ext i
  · simp [meanVel,Net.U,Net.H,value,Prod.fst_sum,Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc]
  · simp [meanVel,Net.Z,Net.G,value,Prod.snd_sum,Finset.sum_apply,Finset.mul_sum,
      mul_left_comm,mul_comm,mul_assoc]

theorem vel_eq (N : Net ι) (a : Data ι κ) :
    N.vel a = meanVel N a - ip a.2 (meanVel N a) • a.2 := by rw [meanVel_eq]; rfl

def switch (w : Pt ι) (a : Data ι κ) : Data ι κ := (fun j => mirror w (a.1 j),mirror w a.2)
theorem mean_switch {w : Pt ι} (hw : TopVec N w) (a : Data ι κ) :
    meanVel (turn N w) (switch w a) = mirror w (meanVel N a) := by
  have E : (turn N w).den (switch w a) = N.den a := by
    simp [Net.den,switch,turn,mirror_twice]
  have Q : (turn N w).q (switch w a) = N.q a := by
    rw [Net.q,E]; simp [switch,turn,mirror_twice,Net.q]
  have P (j : κ) : (turn N w).p j (switch w a) = N.p j a := by
    rw [Net.p,E]; simp [switch,turn,mirror_twice,Net.p]
  have V (x : Pt ι) : value (turn N w) x = value N x := rfl
  simp only [meanVel,Q,P,V]
  simp only [switch,map_add,map_smul,map_sum,mirror_value N _ hw]

theorem vel_switch {w : Pt ι} (hw : TopVec N w) (a : Data ι κ) :
    (turn N w).vel (switch w a) = mirror w (N.vel a) := by
  rw [vel_eq,vel_eq,mean_switch hw,map_sub,map_smul]
  simp only [switch,mirror_ip]

theorem Row.of_vector (hu : ∀ t ≥ 0, UnitPt (x t))
    (h : ∀ t ≥ 0, HasDerivAt x (N.vel (y t,x t)) t) : Row N y x := by
  refine ⟨hu,fun t ht => ?_,fun i t ht => ?_⟩
  · exact (ContinuousLinearMap.fst ℝ ℝ (Vec ι)).hasFDerivAt.comp_hasDerivAt t (h _ ht)
  · exact hasDerivAt_pi.mp
      ((ContinuousLinearMap.snd ℝ ℝ (Vec ι)).hasFDerivAt.comp_hasDerivAt t (h _ ht)) i

theorem Row.rotate {w : Pt ι} (hw : TopVec N w) (r : Row N y x) :
    Row (turn N w) (fun t j => mirror w (y t j)) (fun t => mirror w (x t)) := by
  apply Row.of_vector
  · intro t ht
    unfold UnitPt
    rw [← ip_self,mirror_ip,ip_self]; exact r.unit _ ht
  · intro t ht
    rw [show ((fun j => mirror w (y t j)),mirror w (x t)) = switch w (y t,x t) from rfl,vel_switch hw]
    exact (mirror w).hasFDerivAt.comp_hasDerivAt t (r.vector _ ht)

```

</details>

## What counts as a negligible error?

**Sources** · [Mathematics in Lean, filters and limits](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html)

A property holds **eventually** if it holds for every $t\ge T$ for some $T$. It holds **arbitrarily late** if for every $T$ there is some $t\ge T$ where it holds. Lean calls these `Tail` and `Often`. A **filter** describes which sets count as sufficiently large for a limit. `atTop` uses sets containing an entire final interval. `𝓝 c` uses neighborhoods, sets containing all points sufficiently close to $c$. `Tendsto f atTop (𝓝 c)` means $f(t)\to c$. `filter_upwards` combines eventual claims by working beyond all their thresholds. `=ᶠ[atTop]` is eventual equality.

A quantity is `Bdd` if its absolute value eventually has a fixed upper bound. It is `Fast` if for some $r>0$ its absolute value is eventually at most $e^{-rt}$. The number $r$ may differ between uses. `Fast.zero` says such a quantity tends to zero, while `fast_zero` says the zero function has this property.

A **tail** is the interval $[T,\infty)$ left after ignoring an initial stretch of time. A filter here is a collection of sets that includes the whole domain, contains all larger sets whenever it contains a smaller one, and is closed under finite intersections. For tails the intersection of $[T_1,\infty)$ and $[T_2,\infty)$ is $[\max(T_1,T_2),\infty)$. For neighborhoods take the smaller radius instead. A limit from one filter to another means that the inputs mapped into any required output set form an allowed input set. Lean's `∀ᶠ` means “eventually” and `∃ᶠ` means “frequently.” A frequent statement is the negation of the eventual negation. For example $f(t)>0$ arbitrarily late means that there is no final interval on which $f(t)\le0$ throughout.

<details>
<summary>Lean 4 · Quantities controlled for large time · SymmetricConjecture2.lean 33–39</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L33-L39)

```lean
abbrev Tail (p : ℝ → Prop) := ∀ᶠ t in (atTop : Filter ℝ), p t
abbrev Often (p : ℝ → Prop) := ∃ᶠ t in (atTop : Filter ℝ), p t

def Bdd (f : ℝ → ℝ) : Prop := ∃ C : ℝ, Tail (fun t => |f t| ≤ C)

def Fast (f : ℝ → ℝ) : Prop := ∃ r : ℝ, 0 < r ∧ Tail (fun t => |f t| ≤ exp (-r*t))

```

</details>

Here are the estimates needed repeatedly. For positive $C$ and $r$, $Ce^{-rt}=(Ce^{-rt/2})e^{-rt/2}\le e^{-rt/2}$ eventually, since $Ce^{-rt/2}\to0$. For two fast functions take the smaller rate $r$. Then $|f+g|\le|f|+|g|\le 2e^{-rt}$. Repeat for a finite sum. If $|b|\le B$, then $|bf|\le Be^{-rt}$. An eventually equal function obeys the same eventual bound. For $|f|\le e^{-at}$ and $g\ge e^{-bt}$ with $b<a$, $|f/g|\le e^{-at}/e^{-bt}=e^{-(a-b)t}$.

**Sources** · [Exponential decay](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/SpecialFunctions/Exp.lean#L220) · [Rate estimates](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L94-L153)

Here is how the constants are absorbed. For $r_1,r_2>0$ put $r=\min(r_1,r_2)$. For $t\ge0$, $-r_1t\le-rt$ and $-r_2t\le-rt$. The exponential increases with its input because its derivative is positive. Consequently

$$
 |f+g|\le|f|+|g|\le e^{-r_1t}+e^{-r_2t}
 \le 2e^{-rt}=(2e^{-rt/2})e^{-rt/2}.
$$

Eventually $2e^{-rt/2}\le1$, so $r/2$ is a rate for $f+g$. Similarly $|bf|=|b||f|\le B e^{-rt}=(B e^{-rt/2})e^{-rt/2}$. If $B=0$ the product is zero. The same proof with $b$ constant covers multiplication by a fixed scalar. Induct on the number of terms to treat any finite sum, starting with the empty sum zero.

<details>
<summary>Lean 4 · Sums, products, constants and eventual equality · SymmetricConjecture2.lean 94–153</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L94-L153)

```lean
theorem dexp {r : ℝ} (hr : 0 < r) : Tendsto (fun t => exp (-r*t)) atTop (𝓝 0) :=
  by
    have H : Tendsto (fun t : ℝ => r*t) atTop atTop := tendsto_id.const_mul_atTop hr
    simpa [Function.comp_def, neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp H

theorem Fast.zero {f : ℝ → ℝ} (h : Fast f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨r, hr, h⟩ := h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun t => -exp (-r*t)) atTop (𝓝 0) by simpa using (dexp hr).neg)
    (dexp hr) (h.mono fun _ ht => (abs_le.mp ht).1) (h.mono fun _ ht => (abs_le.mp ht).2)

theorem Fast.of_bound {f : ℝ → ℝ} {C r : ℝ} (hr : 0 < r)
    (h : Tail (fun t => |f t| ≤ C * exp (-r*t))) : Fast f := by
  refine ⟨r/2, by positivity, ?_⟩
  filter_upwards [h, ((dexp (half_pos hr)).const_mul C).eventually
    (gt_mem_nhds (show C*0 < (1:ℝ) by simp))] with t ht he
  refine ht.trans ?_
  rw [show -r*t = -(r/2)*t + -(r/2)*t by ring, exp_add, ← mul_assoc]
  exact mul_le_of_le_one_left (exp_pos _).le he.le

theorem fast_zero : Fast (fun _ => 0) :=
  ⟨1,one_pos, Eventually.of_forall fun _ => by rw [abs_zero]; positivity⟩

theorem Fast.add {f g : ℝ → ℝ} (hf : Fast f) (hg : Fast g) :
    Fast (fun t => f t + g t) := by
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨s,hs,hg⟩ := hg
  refine Fast.of_bound (C := 2) (lt_min hr hs) ?_
  filter_upwards [hf,hg,eventually_ge_atTop (0:ℝ)] with t h k ht
  rw [two_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) ht)))
    (k.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) ht))))

theorem Fast.bmul {f g : ℝ → ℝ} (hf : Fast f) (hg : Bdd g) :
    Fast (fun t => g t * f t) := by
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨C,hg⟩ := hg
  refine Fast.of_bound (C := C) hr ?_
  filter_upwards [hf,hg] with t h k
  rw [abs_mul]
  exact mul_le_mul k h (abs_nonneg _) ((abs_nonneg _).trans k)

theorem Fast.congr {f g : ℝ → ℝ} (hf : Fast f) (e : f =ᶠ[atTop] g) : Fast g := by
  obtain ⟨r,hr,hf⟩ := hf
  exact ⟨r,hr,(hf.and e).mono fun _ h => h.2 ▸ h.1⟩

theorem Fast.const_mul {f : ℝ → ℝ} (hf : Fast f) (c : ℝ) :
    Fast (fun t => c * f t) :=
  hf.bmul ⟨|c|,Eventually.of_forall (fun _ => le_rfl)⟩

theorem fast_sum {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i ∈ I, Fast (f i)) :
    Fast (fun t => ∑ i ∈ I, f i t) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using fast_zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

```

</details>

The next rule keeps track of the loss in the exponent. If $|f(t)|\le e^{-at}$ and $g(t)\ge e^{-bt}>0$ with $b<a$, then $|f(t)/g(t)|\le e^{-at}/e^{-bt}=e^{-at+bt}=e^{-(a-b)t}$. The retained rate $a-b$ is positive.

<details>
<summary>Lean 4 · Dividing by a slower exponential · SymmetricConjecture2.lean 349–359</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L349-L359)

```lean
theorem fast_scale {f : ℝ → ℝ} {a : ℝ} (_ha : 0 < a) (h : Tail (fun t => |f t| ≤ exp (-a*t)))
    {g : ℝ → ℝ} {b : ℝ} (hb : b < a) (hg : Tail (fun t => exp (-b*t) ≤ g t)) :
    Fast (fun t => f t / g t) := by
  refine ⟨a-b,sub_pos.mpr hb, ?_⟩
  filter_upwards [h,hg] with t hf hgt
  rw [abs_div, show -(a-b)*t = -a*t - (-b*t) by ring,exp_sub]
  exact div_le_div₀ (exp_pos _).le hf ((exp_pos _)) (hgt.trans (le_abs_self _))

end CSA
end

```

</details>

## What an earlier row contributes

**Sources** · [Compact extrema](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Topology/Order/Compact.lean#L270) · [Weights and earlier rows](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L995-L1057)

A bound is **uniform** over a family of inputs if one number works for every input in the family. For a fixed row the joint closed ball of radius one includes its current token and all its earlier tokens in the maximum norm. Each denominator is positive on this whole ball. Division therefore preserves continuity there. A continuous strictly positive function on a compact nonempty set has a minimum at some point in the set. Its value at that point is positive, which is stronger than just knowing positivity separately at each input.

Call a row **good** when it stays unit, tends to $e$ and every remaining coordinate $z_a$ is fast. A good prefix means every earlier row is good. A good row satisfies $1-u=(1-u^2)/(1+u)=\sum_a z_a^2/(1+u)$ eventually, with $1+u\ge1$. Thus its first coordinate also approaches its limit exponentially. On the compact ball all weights and coefficients built continuously from the current data are bounded. The self weight has a positive minimum $q_0$ since it is strictly positive everywhere there. With at least one earlier token, eventually every $u_j\ge1/2$. Fix such an earlier index $j_0$. Its weight has a positive minimum $p_0$. Thus $H\ge\lambda\sum_j p_j/2\ge\lambda p_0/2>0$. Each $G_a=\mu_a\sum_j p_j z_{ja}$ is fast.

For the first-coordinate estimate, use $u^2+\sum_a z_a^2=1$ and expand $(1-u)(1+u)=1+u-u-u^2=1-u^2$. Once $u\ge0$,

$$
 0\le 1-u=\frac{\sum_a z_a^2}{1+u}\le\sum_a z_a^2 .
$$

Each $|z_a^2|=|z_a||z_a|\le1\cdot|z_a|$. Hence the last sum is fast. For $H$ we use that all earlier first coordinates exceed $1/2$ after the largest of their finitely many starting times. Every summand is then nonnegative. For any one earlier $j_0$,

$$
 H=\lambda\sum_j p_j u_j
 \ge\lambda p_{j_0}u_{j_0}
 \ge\lambda p_0(1/2)=:h>0 .
$$

For $G_a$, the weights are at most one, so
$|G_a|\le|\mu_a|\sum_j p_j|z_{ja}|\le|\mu_a|\sum_j |z_{ja}|$.
This is fast by the estimates just proved. With an empty prefix there is no $j_0$. We treat that case separately below.

<details>
<summary>Lean 4 · Positive uniform weights and a good prefix · SymmetricConjecture2.lean 995–1057</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L995-L1057)

```lean
/-! ## 7. Uniform lower bounds and nondegeneracy of the frozen drift -/

noncomputable section
open Filter Topology Set Real
namespace CSA
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped ContDiff
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem onBall {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} (hf : Continuous f) {x : ℝ → E} (hx : Tail (fun t => ‖x t‖ ≤ 1)) :
    Bdd (fun t => f (x t)) := by
  obtain ⟨C,h⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C,hx.mono fun t ht => by simpa using h (x t) (by simpa [Metric.mem_closedBall] using ht)⟩

theorem minBall {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} (hf : Continuous f) (hp : ∀ a, ‖a‖ ≤ 1 → 0 < f a) :
    ∃ c > 0, ∀ a, ‖a‖ ≤ 1 → c ≤ f a := by
  obtain ⟨x,hx,h⟩ := (isCompact_closedBall (0:E) 1).exists_isMinOn
    ⟨0,Metric.mem_closedBall_self zero_le_one⟩ hf.continuousOn
  exact ⟨_,hp x (by simpa [Metric.mem_closedBall] using hx),fun a ha => h (show a ∈ Metric.closedBall (0:E) 1 by simpa [Metric.mem_closedBall] using ha)⟩

structure Good (x : ℝ → Pt ι) : Prop where
  unit : ∀ t ≥ 0, UnitPt (x t)
  lim : Tendsto x atTop (𝓝 pole)
  rate : ∀ i, Fast (fun t => (x t).2 i)
def Prior (y : ℝ → κ → Pt ι) : Prop := ∀ j, Good (fun t => y t j)
variable {y : ℝ → κ → Pt ι} {x : ℝ → Pt ι}
omit [Fintype κ] in
theorem Prior.lim (h : Prior y) : Tendsto y atTop (𝓝 north) :=
  tendsto_pi_nhds.mpr fun j => (h j).lim
theorem Prior.bd (h : Prior y) {t : ℝ} (ht : 0 ≤ t) : ‖y t‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ((h j).unit _ ht).norm
theorem Prior.ball (h : Prior y) (hx : ∀ t ≥ 0, UnitPt (x t)) :
    Tail (fun t => ‖(y t,x t)‖ ≤ 1) :=
  (eventually_ge_atTop (0:ℝ)).mono fun _ ht => max_le (h.bd ht) (hx _ ht).norm

namespace Net
variable (N : Net ι)
theorem Gfast (hy : Prior y) (hx : ∀ t ≥ 0, UnitPt (x t)) (i : ι) :
    Fast (fun t => N.G i (y t,x t)) :=
  (fast_sum Finset.univ (fun j t => N.p j (y t,x t) * (y t j).2 i)
    (fun j _ => ((hy j).rate i).bmul (onBall (N.p_cd j).continuous (hy.ball hx)))).const_mul _
theorem qMin : ∃ c > 0, ∀ a : Data ι κ, ‖a‖ ≤ 1 → c ≤ N.q a :=
  minBall N.q_cd.continuous fun _ _ => N.q_pos _
variable [Nonempty κ]
theorem HMin : ∃ c > 0, ∀ a : Data ι κ, ‖a‖ ≤ 1 → (∀ j, 1/2 ≤ (a.1 j).1) → c ≤ N.H a := by
  obtain ⟨j⟩ := ‹Nonempty κ›
  obtain ⟨c,hc,h⟩ := minBall (N.p_cd j).continuous fun _ _ => N.p_pos _ _
  refine ⟨N.lam*(c*(1/2)),mul_pos N.pos (by positivity),fun a ha hh => ?_⟩
  apply mul_le_mul_of_nonneg_left _ N.pos.le
  exact (mul_le_mul (h a ha) (hh j) (by norm_num) (N.p_pos _ _).le).trans
    (Finset.single_le_sum (f := fun k => N.p k a * (a.1 k).1)
      (fun k _ => mul_nonneg (N.p_pos _ _).le (le_trans (by norm_num) (hh k))) (Finset.mem_univ j))

theorem Hpos (hy : Prior y) (hx : ∀ t ≥ 0, UnitPt (x t)) :
    ∃ c > 0, Tail (fun t => c ≤ N.H (y t,x t)) := by
  obtain ⟨c,hc,h⟩ := N.HMin (κ := κ)
  have he : Tail (fun t => ∀ j, 1/2 ≤ (y t j).1) :=
    eventually_all.mpr fun j => (continuous_fst.tendsto _ |>.comp (hy j).lim).eventually_const_le (by norm_num [pole])
  exact ⟨c,hc,((hy.ball hx).and he).mono fun _ ht => h _ ht.1 ht.2⟩

```

</details>

## A level that can be crossed only one way

**Sources** · [one-way boundary inequality](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Calculus/MeanValue.lean#L180) · [mean value theorem](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Calculus/Deriv/MeanValue.lean#L118) · [limit from lower and upper limits](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Topology/Order/LiminfLimsup.lean#L194)

A **level** $k$ is a height we compare with the graph of a function $f$. A crossing downward would take us from a value at least $k$ to a later value below $k$. A **barrier** is a level, possibly moving, which the function cannot cross in a given direction. The comparison result applied by Lean states that an initial ordering persists when at every point of equality the derivative of the lower function is strictly smaller than that of the upper one. Applying it to $-f$ and $-k$ reverses the order. The underlying reason is the following calculus argument.

Suppose a differentiable function $f$ has $f'>0$ each time it equals a fixed level $k$ after some time. Once at or above the level it cannot go below it. Otherwise take a later point below it and the last equality before that point. This last equality exists by continuity on the closed interval. A positive derivative gives points immediately to its right above the level, forcing another equality before the lower point. This is a contradiction. Lean uses a boundary comparison theorem on $-f$. Subtracting a moving level $B(t)$ replaces the test with $f'>B'$ at $f=B$. Reversing signs gives the downward version.

<details>
<summary>Lean 4 · Fixed levels and contradictory repeated crossings · SymmetricConjecture2.lean 40–60</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L40-L60)

```lean
theorem above {f d : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b) (ha : k ≤ f a)
    (hd : ∀ t ≥ a, HasDerivAt f (d t) t)
    (hg : ∀ t ≥ a, f t = k → 0 < d t) : k ≤ f b := by
  have P := image_le_of_deriv_right_lt_deriv_boundary (a := a) (b := b)
    (f := fun t => -f t) (f' := fun t => -d t) (B := fun _ => -k) (B' := fun _ => 0)
    (fun t ht => (hd t ht.1).neg.continuousAt.continuousWithinAt)
    (fun t ht => (hd t ht.1).neg.hasDerivWithinAt)
    (neg_le_neg ha) (fun t => hasDerivAt_const _ _)
    (fun t ht h => neg_lt_zero.mpr (hg t ht.1 (neg_inj.mp h)))
    (right_mem_Icc.mpr hab)
  exact neg_le_neg_iff.mp P

theorem noDown {f d : ℝ → ℝ} {k : ℝ} (hd : Tail (fun t => HasDerivAt f (d t) t))
    (hg : Tail (fun t => f t = k → 0 < d t))
    (hp : Often (fun t => k < f t)) (hn : Often (fun t => f t < k)) : False := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hd.and hg)
  obtain ⟨s, hs, h⟩ := frequently_atTop.1 hp T
  obtain ⟨t, ht, ht'⟩ := frequently_atTop.1 hn s
  exact ht'.not_ge (above ht h.le (fun x hx => (hT x (hs.trans hx)).1)
    (fun x hx => (hT x (hs.trans hx)).2))

```

</details>

For a moving barrier let $g=f-B$. At equality $g=0$ and $g'=f'-B'>0$. A single late observation $f(T)>B(T)$ after the derivative test has started is enough. The fixed-level result for $g$ gives $g(t)\ge0$ for $t\ge T$. The assumption of arbitrarily late observations guarantees we can choose such a $T$ no matter where the derivative test begins.

<details>
<summary>Lean 4 · Moving levels · SymmetricConjecture2.lean 291–308</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L291-L308)

```lean
theorem barrier {f d B D : ℝ → ℝ}
    (hd : Tail (fun t => HasDerivAt f (d t) t))
    (hb : Tail (fun t => HasDerivAt B (D t) t))
    (hg : Tail (fun t => f t = B t → D t < d t))
    (hf : Often (fun t => B t < f t)) :
    Tail (fun t => B t ≤ f t) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hd.and (hb.and hg))
  obtain ⟨a, ha, ia⟩ := frequently_atTop.1 hf T
  filter_upwards [eventually_ge_atTop a] with b h
  exact image_le_of_deriv_right_lt_deriv_boundary' (a := a) (b := b)
    (f := B) (f' := D) (B := f) (B' := d)
    (fun t ht => (hT t (ha.trans ht.1)).2.1.continuousAt.continuousWithinAt)
    (fun t ht => (hT t (ha.trans ht.1)).2.1.hasDerivWithinAt)
    ia.le (fun t ht => (hT t (ha.trans ht.1)).1.continuousAt.continuousWithinAt)
    (fun t ht => (hT t (ha.trans ht.1)).1.hasDerivWithinAt)
    (fun t ht e => (hT t (ha.trans ht.1)).2.2 e.symm)
    (right_mem_Icc.mpr h)

```

</details>

If $|f|\le C$ eventually and $f'\ge c>0$ eventually, the mean value theorem gives $2C\ge f(t)-f(T)\ge c(t-T)$, impossible for $t>T+2C/c$. The same applies to $-f$. Thus if a bounded function's derivative has a limit, that limit is zero. For `expRise` suppose $f(T)>0$, $c>0$ and $f'\ge cf$ whenever $f>0$ from $T$ on. Compare with $B(t)=f(T)e^{(c/2)(t-T)}$. Initially $B(T)=f(T)$. At every equality we have $f=B>0$ and

$$
 f'-B'\ge cf-(c/2)B=cB-(c/2)B=(c/2)B>0.
$$

The crossing rule for $f-B$ gives $f(t)\ge B(t)$ for all $t\ge T$. Since $B(t)$ eventually exceeds any fixed bound, a bounded $f$ cannot have that positive starting value.

<details>
<summary>Lean 4 · A fixed positive drift is impossible · SymmetricConjecture2.lean 80–93</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L80-L93)

```lean
theorem noDrift {f d : ℝ → ℝ} (hb : Bdd f) (hd : Tail (fun t => HasDerivAt f (d t) t))
    {c : ℝ} (hc : 0 < c) (hg : Tail (fun t => c ≤ d t)) : False := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hd.and (hC.and hg))
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop T).and
    ((tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop hc |>.eventually
      (eventually_gt_atTop (2*C)))).exists
  obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope f d ht
    (fun x hx => (hT x hx.1).1.continuousAt.continuousWithinAt)
    (fun x hx => (hT x hx.1.le).1)
  have := (le_div_iff₀ (sub_pos.mpr ht)).mp ((hT s hs.1.le).2.2.trans_eq eq)
  simp only [id_eq, ← sub_eq_add_neg] at ht'
  linarith [(abs_le.mp (hT T le_rfl).2.1).1,(abs_le.mp (hT t ht.le).2.1).2]

```

</details>

The signs in the next two proofs matter. If the limiting derivative is $c<0$, applying the positive drift test to $-f$ gives a lower bound $(-c)/2>0$ for its derivative eventually. If $c>0$ apply it directly with $c/2$. Only zero remains. For exponential growth Lean compares $-f$ with $-B$, so its upper comparison $-f\le-B$ returns $f\ge B$.

<details>
<summary>Lean 4 · Derivative limits and positive exponential growth · SymmetricConjecture2.lean 154–198</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L154-L198)

```lean
theorem zero_deriv_limit {f d : ℝ → ℝ} (hb : Bdd f)
    (hd : Tail (fun t => HasDerivAt f (d t) t))
    {c : ℝ} (h : Tendsto d atTop (𝓝 c)) : c = 0 := by
  rcases lt_trichotomy c 0 with h'|h'|h'
  · obtain ⟨C,hb⟩ := hb
    exact (noDrift (f := fun t => -f t) (d := fun t => -d t)
      ⟨C, hb.mono fun t ht => by rwa [abs_neg]⟩ (hd.mono fun t ht => ht.neg)
      (half_pos (neg_pos.mpr h')) (h.neg.eventually_const_le (half_lt_self (neg_pos.mpr h')))).elim
  · exact h'
  · exact (noDrift hb hd (half_pos h') (h.eventually_const_le (half_lt_self h'))).elim

theorem expDominates {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tail (fun t => C * exp (-c*t) < 1) :=
  ((dexp hc).const_mul C).eventually (gt_mem_nhds (by simp))

theorem expRise {f d : ℝ → ℝ} (hb : Bdd f)
    {T c : ℝ} (hc : 0 < c) (hT : 0 < f T)
    (hd : ∀ t ≥ T, HasDerivAt f (d t) t)
    (hg : ∀ t ≥ T, 0 < f t → c * f t ≤ d t) : False := by

  let B := fun t => f T * exp (c/2*(t-T))
  have db : ∀ t, HasDerivAt (fun s => -B s) (-(c/2 * B t)) t := by
    intro t
    convert (((((hasDerivAt_id' t).sub_const T).const_mul (c/2)).exp.const_mul (f T)).neg) using 1
    dsimp [B]; ring
  obtain ⟨C,hC⟩ := hb
  have large : Tendsto B atTop atTop :=
    (tendsto_exp_atTop.comp
      ((tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop (half_pos hc))).const_mul_atTop hT
      |>.congr' (Eventually.of_forall fun x => by simp [B, sub_eq_add_neg])
  obtain ⟨t,ht,ht',hbig⟩ := ((eventually_ge_atTop T).and (hC.and
    (large.eventually (eventually_gt_atTop C)))).exists
  have step := image_le_of_deriv_right_lt_deriv_boundary (a := T) (b := t)
    (f := fun u => -f u) (f' := fun u => -d u)
    (fun u hu => (hd u hu.1).neg.continuousAt.continuousWithinAt)
    (fun u hu => (hd u hu.1).neg.hasDerivWithinAt)
    (show -f T ≤ -B T by simp [B]) db (by
      intro u hu eq
      have e : f u = B u := neg_inj.mp eq
      have pos : 0 < B u := mul_pos hT (exp_pos _)
      have := hg u hu.1 (e.symm ▸ pos)
      rw [e] at this
      linarith [mul_pos hc pos]) (right_mem_Icc.mpr ht)
  exact hbig.not_ge ((neg_le_neg_iff.mp step).trans (abs_le.mp ht').2)

```

</details>

## Why one-way crossings give a limit

**Sources** · [Lower and upper limits](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Topology/Order/LiminfLimsup.lean#L194) · [Intermediate value theorem](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Topology/Order/IntermediateValue.lean#L527-L540) · [Cauchy criterion](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Topology/UniformSpace/Cauchy.lean#L417) · [Crossing test in Lean](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L61-L79)

A **lower bound** of a set of numbers lies below or at every member. Its greatest possible value is the **infimum**, written $\inf$. An **upper bound** lies above or at every member. Its least possible value is the **supremum**, written $\sup$. Completeness of the reals gives these numbers for nonempty sets bounded on the appropriate side. For the open interval $(0,1)$ they are $0$ and $1$, though neither endpoint belongs to the interval. Fix a time after which $|f|\le C$. For each later $T$ form

$$
 l_T=\inf\{f(t):t\ge T\},\qquad u_T=\sup\{f(t):t\ge T\}.
$$

Moving $T$ forward removes choices, so $l_T$ can only increase and $u_T$ can only decrease. Write $l=\sup_T l_T$ and $u=\inf_T u_T$. Each $l_T$ is below every $u_S$, as we see by taking any time $t\ge\max(T,S)$ and writing $l_T\le f(t)\le u_S$. Thus $l\le u$.

For a bounded function the **lower limit** is the limiting value of the greatest lower bounds of its tails. The **upper limit** uses least upper bounds. If they differ, any intermediate level has values on both sides arbitrarily late. If every open interval contains a level that eventually admits only one crossing direction, choose one between these limits. Either direction contradicts the preceding argument. Thus the limits agree, which means that the function converges. This is `converge`. It does not require the function itself to move in one direction.

If $l<k<u$ and eventually $f\ge k$, there would be a $T$ with $l_T\ge k$, making $l\ge k$, a contradiction. So $f<k$ arbitrarily late. Exchanging lower with upper shows $f>k$ arbitrarily late too. Choose $k$ inside $(l,u)$ with one of the two allowed derivative signs. In the positive case start at a sufficiently late value above $k$ and then choose a later value below $k$. The crossing rule forbids this. In the negative case exchange the two choices and use $-f$. Hence $l=u$. With $a=l=u$ and $\varepsilon>0$, find $T,S$ with $l_T>a-\varepsilon$ and $u_S<a+\varepsilon$. Then for $t\ge\max(T,S)$,

$$
 a-\varepsilon<l_T\le f(t)\le u_S<a+\varepsilon,
$$

which is exactly $f(t)\to a$.

<details>
<summary>Lean 4 · Convergence from a dense set of tests · SymmetricConjecture2.lean 61–79</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L61-L79)

```lean
theorem converge {f d : ℝ → ℝ} (hb : Bdd f)
    (hd : Tail (fun t => HasDerivAt f (d t) t))
    (sep : ∀ a b : ℝ, a < b → ∃ k ∈ Ioo a b,
      Tail (fun t => f t = k → 0 < d t) ∨ Tail (fun t => f t = k → d t < 0)) :
    ∃ c, Tendsto f atTop (𝓝 c) := by
  obtain ⟨C,hC⟩ := hb
  have hu : IsBoundedUnder (· ≤ ·) atTop f := ⟨C,hC.mono fun t h => (abs_le.mp h).2⟩
  have hl : IsBoundedUnder (· ≥ ·) atTop f := ⟨-C,hC.mono fun t h => (abs_le.mp h).1⟩
  refine ⟨_, tendsto_of_liminf_eq_limsup rfl ?_ hu hl⟩
  by_contra ht
  obtain ⟨k, hk, hs⟩ := sep _ _ (lt_of_le_of_ne (liminf_le_limsup hu hl) (Ne.symm ht))
  have hn := frequently_lt_of_liminf_lt hu.isCoboundedUnder_ge hk.1
  have hp := frequently_lt_of_lt_limsup hl.isCoboundedUnder_le hk.2
  rcases hs with h|h
  · exact noDown hd h hp hn
  · exact noDown (f := fun t => -f t) (d := fun t => -d t) (k := -k)
      (hd.mono fun _ h => h.neg) (h.mono fun _ h e => neg_pos.mpr (h (neg_inj.mp e)))
      (hn.mono fun _ h => neg_lt_neg h) (hp.mono fun _ h => neg_lt_neg h)

```

</details>

One more consequence will be useful. If $|f'|\le e^{-rt}$ eventually, put $G=e^{-rt}/r$. Both $(f+G)'=f'-e^{-rt}$ and $(-f+G)'=-f'-e^{-rt}$ are nonpositive. For $b\ge a$ sufficiently late this gives $|f(b)-f(a)|\le G(a)-G(b)\le G(a)\to0$. More explicitly, given $\varepsilon>0$, choose $T$ late enough for $G(T)<\varepsilon/2$. For $x,y\ge T$ the triangle inequality gives $|f(x)-f(y)|\le |f(x)-f(T)|+|f(y)-f(T)|\le2G(T)<\varepsilon$. Such a family of values is called **Cauchy**. Completeness of the real numbers means that these values approach a real limit.

For the derivative estimate, the chain rule gives $G'=(-r)e^{-rt}/r=-e^{-rt}$. The mean value theorem applied to both functions gives

$$
\begin{aligned}
 f(b)+G(b)&\le f(a)+G(a),\\
 -f(b)+G(b)&\le -f(a)+G(a).
\end{aligned}
$$

Subtract the entries at $a$ and move $G(b)$ to the other side. Both $f(b)-f(a)$ and its negative are at most $G(a)-G(b)$. Their maximum is $|f(b)-f(a)|$, yielding the bound used above.

<details>
<summary>Lean 4 · Fast derivative implies a limit · SymmetricConjecture2.lean 309–348</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L309-L348)

```lean
theorem fast_deriv_limit {f d : ℝ → ℝ} (hd : Tail (fun t => HasDerivAt f (d t) t))
    (hg : Fast d) : ∃ c, Tendsto f atTop (𝓝 c) := by
  obtain ⟨r, hr, h⟩ := hg
  let G := fun t => exp (-r*t)/r
  have Gd (x : ℝ) : HasDerivAt G (-exp (-r*x)) x := by
    convert (((hasDerivAt_id' x).const_mul (-r)).exp.div_const r) using 1
    field_simp
  have m : ∀ᶠ a : ℝ in atTop, ∀ b ≥ a, |f b - f a| ≤ G a := by
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hd.and h)
    filter_upwards [eventually_ge_atTop T] with a ha
    intro b hab
    rcases hab.eq_or_lt with rfl|hab
    · simp [G, (div_pos (exp_pos _) hr).le]
    have aux (s : ℝ) (hs : s = 1 ∨ s = -1) :
        s * (f b - f a) ≤ G a := by
      let F := fun t => s*f t + G t
      let D := fun t => s*d t + -exp (-r*t)
      have hh (t) (ht : a ≤ t) : HasDerivAt F (D t) t :=
        ((hT t (ha.trans ht)).1.const_mul s).add (Gd t)
      obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope F D hab
        (fun t ht => (hh t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => hh t ht.1.le)
      have dl : D t ≤ 0 := by
        have h' := abs_le.mp (hT t (ha.trans ht.1.le)).2
        dsimp [D]; rcases hs with rfl|rfl <;> linarith
      rw [eq,div_nonpos_iff] at dl
      have := dl.resolve_left (fun k => (sub_pos.mpr hab).not_ge k.2)
      dsimp [F] at this
      linarith [show 0 < G b from div_pos (exp_pos _) hr]
    exact abs_le.mpr ⟨by linarith [aux (-1) (.inr rfl)],by linarith [aux 1 (.inl rfl)]⟩
  have hG : Tendsto G atTop (𝓝 0) := by simpa [G] using (dexp hr).div_const r
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  obtain ⟨t,ht,he⟩ := (m.and (hG.eventually_lt_const (half_pos hε))).exists
  refine ⟨f '' Ici t, image_mem_map (Ici_mem_atTop _), ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  calc dist (f x) (f y) ≤ dist (f x) (f t) + dist (f y) (f t) := dist_triangle_right _ _ _
       _ < ε := by rw [Real.dist_eq,Real.dist_eq]; linarith [ht x hx,ht y hy]

```

</details>

## A small forcing term

**Sources** · [differential comparison](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Calculus/MeanValue.lean#L180) · [exponential bounds](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/ODE/Gronwall.lean#L131)

Consider $f'=bf+g$ with $|g|\le e^{-rt}$ eventually, $r>0$. Two estimates work even if $b$ varies with time. The main proof uses the damping estimate. The file also proves the growth estimate below, which we include to explain that code.

**Damping.** If $b\le-c<0$ then $ff'=bf^2+fg\le-cf^2+|f||g|$. Choose $k=\min(c/2,r/2)$ and $T$ so late that $e^{-(r-k)t}<c-k$ thereafter. Let $B(t)=Ce^{-kt}$ with $C=|f(T)|/e^{-kT}+1$. Then $B(T)>|f(T)|$ and $|g|<(c-k)e^{-kt}\le(c-k)B$. At $f^2=B^2$,

$$
 (f^2)'=2ff'\le-2cB^2+2B|g|
 <-2cB^2+2(c-k)B^2=-2kB^2=(B^2)'.
$$

The moving barrier prevents $f^2$ from rising above $B^2$. Therefore $f$ is fast.

The choice of $k$ gives $c-k\ge c/2>0$ and $r-k\ge r/2>0$. At the initial time,

$$
 B(T)=\left(\frac{|f(T)|}{e^{-kT}}+1\right)e^{-kT}
      =|f(T)|+e^{-kT}>|f(T)|.
$$

For later times $|g|\le e^{-rt}=e^{-(r-k)t}e^{-kt}<(c-k)e^{-kt}$. Since $C\ge1$ this is at most $(c-k)B$. At contact $|f|=B$ because $B>0$. In particular $2B(c-k)B=2(c-k)B^2$. The remaining coefficient is $-2c+2(c-k)=-2k$. On the other hand $B'=-kB$, so $(B^2)'=2BB'=-2kB^2$. Applying the comparison with $B^2$ above $f^2$ and taking square roots gives $|f|\le Ce^{-kt}$. Absorb $C$ into the rate as before.

<details>
<summary>Lean 4 · The stable inequality · SymmetricConjecture2.lean 244–290</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L244-L290)

```lean
theorem fast_stable {f d g : ℝ → ℝ}
    (hd : Tail (fun t => HasDerivAt f (d t) t))
    {c : ℝ} (hc : 0 < c) (hg : Fast g)
    (ine : Tail (fun t => f t*d t ≤ -(c * (f t)^2) + |f t| * |g t|)) : Fast f := by
  obtain ⟨r, hr, hg⟩ := hg
  let k := min (c/2) (r/2)
  have hk : 0 < k := lt_min (half_pos hc) (half_pos hr)
  have ck : 0 < c-k := by linarith [show k ≤ c/2 from min_le_left _ _]
  have rk : 0 < r-k := by linarith [show k ≤ r/2 from min_le_right _ _]
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (hd.and (hg.and (ine.and ((dexp rk).eventually_lt_const ck))))
  let C := |f T| / exp (-k*T) + 1
  have C1 : 1 ≤ C := le_add_of_nonneg_left (div_nonneg (abs_nonneg _) (exp_pos _).le)
  have C0 : 0 < C := lt_of_lt_of_le one_pos C1
  let B := fun s => C * exp (-k*s)
  have BB (t : ℝ) : HasDerivAt (fun s => B s ^ 2) (-(2*k) * B t ^ 2) t := by
    convert ((((hasDerivAt_id' t).const_mul (-k)).exp.const_mul C).pow 2) using 1
    simp [B]; ring
  have init : f T ^2 ≤ B T ^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    dsimp [B,C]
    rw [add_mul,div_mul_cancel₀ _ (exp_pos _).ne']
    exact le_add_of_nonneg_right (by positivity)
  have df (x : ℝ) (hx : T ≤ x) : HasDerivAt (fun s => f s ^2) (2*f x*d x) x := by
    simpa using (hT x hx).1.pow 2
  refine Fast.of_bound (C := C) hk ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  have HH := image_le_of_deriv_right_lt_deriv_boundary (a := T) (b := t)
    (f := fun u => f u ^ 2) (f' := fun u => 2 * f u * d u)
    (fun u hu => (df u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => (df u hu.1).hasDerivWithinAt)
    init BB (by
      intro u hu eq
      obtain ⟨_,hg',hi,hsm⟩ := hT u hu.1
      have pos : 0 < B u := mul_pos C0 (exp_pos _)
      change f u ^ 2 = B u ^ 2 at eq
      have e : |f u| = B u := (le_antisymm (sq_le_sq.mp eq.le) (sq_le_sq.mp eq.ge)).trans (abs_of_pos pos)
      have bound : |g u| < (c-k) * B u := by
        apply hg'.trans_lt
        rw [show -r*u = -(r-k)*u + -k*u by ring,exp_add]
        exact (mul_lt_mul_of_pos_right hsm (exp_pos _)).trans_le
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (exp_pos _).le C1) ck.le)
      rw [e,eq] at hi
      linarith [mul_lt_mul_of_pos_left bound pos]) (right_mem_Icc.mpr ht)
  exact (sq_le_sq.mp HH).trans_eq (abs_of_pos (show 0 < B t from mul_pos C0 (exp_pos _)))

```

</details>

**Growth with bounded output.** Assume $b\ge c>0$ and $f$ bounded. Then $ff'\ge cf^2-|f||g|$. Let $F=f^2-e^{-rt}$. Whenever $F>0$ sufficiently late, $|f|>e^{-rt/2}$ and $|g|\le e^{-rt}\le(c/2)e^{-rt/2}<(c/2)|f|$. Therefore

$$
 F'=2ff'+re^{-rt}\ge 2cf^2-2|f||g|+re^{-rt}
 \ge cf^2\ge cF .
$$

Positive $F$ would grow without bound. Hence $F\le0$ eventually and $|f|\le e^{-rt/2}$. The two comparison proofs use only the displayed inequalities for $ff'$. This also lets us apply them to groups of coordinates.

**Sources** · [Bounded solutions of the expanding inequality](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L201-L243) · [Positive comparison](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L169-L198)

To see where the factor $c/2$ comes from, take $T$ so late that $e^{-rt/2}\le c/2$ thereafter. Then $e^{-rt}=(e^{-rt/2})^2\le(c/2)e^{-rt/2}$. With $F>0$ the positive square roots give $|f|>e^{-rt/2}$. The error satisfies $2|f||g|\le2|f|(c/2)|f|=cf^2$. Substitution yields

$$
 F'\ge 2cf^2-cf^2+re^{-rt}=cf^2+re^{-rt}
 \ge cf^2\ge c(f^2-e^{-rt})=cF .
$$

If $|f|\le D$ and $t\ge0$ then $|F|\le f^2+e^{-rt}\le D^2+1$. Thus the positive growth argument applies to a bounded function. We conclude $F\le0$, meaning $f^2\le e^{-rt}$, or $|f|\le e^{-rt/2}$.

<details>
<summary>Lean 4 · The unstable inequality for bounded solutions · SymmetricConjecture2.lean 199–243</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L199-L243)

```lean
/-- Small forcing cannot hold a bounded solution away from zero under a uniform
    positive or negative linear drift. -/
theorem fast_growing {f d g : ℝ → ℝ} (hb : Bdd f)
    (hd : Tail (fun t => HasDerivAt f (d t) t))
    {c : ℝ} (hc : 0 < c) (hg : Fast g)
    (ine : Tail (fun t => c*(f t)^2 ≤ f t * d t + |f t| * |g t|)) : Fast f := by
  obtain ⟨r, hr, hg⟩ := hg
  refine ⟨r/2, half_pos hr, ?_⟩
  have sm : Tail (fun t => exp (-r*t) ≤ c/2 * exp (-(r/2)*t)) := by
    filter_upwards [(dexp (half_pos hr)).eventually_le_const (half_pos hc)] with t h
    rw [show -r*t = -(r/2)*t + -(r/2)*t by ring,exp_add]
    exact mul_le_mul_of_nonneg_right h (exp_pos _).le
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hd.and (hg.and (ine.and sm)))
  obtain ⟨C,hC⟩ := hb
  filter_upwards [eventually_ge_atTop T] with t ht
  by_contra! h
  let F := fun s => f s ^ 2 - exp (-r*s)
  let D := fun s => 2 * f s * d s + r*exp (-r*s)
  have hpos : 0 < F t := by
    apply sub_pos.mpr
    rw [show -r*t = -(r/2)*t + -(r/2)*t by ring,exp_add,← sq]
    exact (sq_lt_sq.mpr (by rwa [abs_of_pos (exp_pos _)]))
  apply expRise (d := D) _ hc hpos
  · intro s hs
    have der := (hT s (ht.trans hs)).1
    convert (der.pow 2).sub (((hasDerivAt_id' s).const_mul (-r)).exp) using 1
    simp [D]; ring
  · intro s hs hp
    obtain ⟨_,hg',hi,hsm⟩ := hT s (ht.trans hs)
    have hlt : exp (-(r/2)*s) < |f s| := by
      have hh := sub_pos.mp hp
      rw [show -r*s = -(r/2)*s + -(r/2)*s by ring,exp_add,← sq] at hh
      simpa using sq_lt_sq.mp hh
    have Q := mul_le_mul_of_nonneg_left (hg'.trans (hsm.trans
      (mul_le_mul_of_nonneg_left hlt.le (half_pos hc).le))) (abs_nonneg (f s))
    rw [show |f s| * (c/2 * |f s|) = c/2 * f s ^2 by
      rw [← sq_abs (f s)]; ring] at Q
    dsimp [F,D]
    linarith [mul_pos hr (exp_pos (-r*s)),mul_pos hc (exp_pos (-r*s))]
  · refine ⟨C^2+1, ?_⟩
    filter_upwards [hC,(dexp hr).eventually_le_const zero_lt_one] with s h1 h2
    exact (abs_sub _ _).trans (add_le_add (by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 _)
      (by rwa [abs_of_pos (exp_pos _)]))

```

</details>

The two substitutions used by Lean are $ff'=f(bf+g)=bf^2+fg$ and $-|f||g|\le fg\le |f||g|$. If $b\le-c$ multiply that bound by $f^2\ge0$ and use the upper estimate on $fg$. If $b\ge c$ do the same with the lower estimate. This gives respectively the hypotheses of `fast_stable` and `fast_growing`.

<details>
<summary>Lean 4 · Substituting a scalar differential equation in both estimates · SymmetricConjecture2.lean 600–620</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L600-L620)

```lean
theorem fast_stable_eq {f b g : ℝ → ℝ} (hg : Fast g)
    (hd : Tail (fun t => HasDerivAt f (b t * f t + g t) t))
    {c : ℝ} (hc : 0 < c) (hb : Tail (fun t => b t ≤ -c)) : Fast f := by
  apply fast_stable hd hc hg
  filter_upwards [hb] with t h
  have H := le_abs_self (f t * g t)
  rw [abs_mul] at H
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (f t))]

theorem fast_growing_eq {f b g : ℝ → ℝ} (hf : Bdd f) (hg : Fast g)
    (hd : Tail (fun t => HasDerivAt f (b t * f t + g t) t))
    {c : ℝ} (hc : 0 < c) (hb : Tail (fun t => c ≤ b t)) : Fast f := by
  apply fast_growing hf hd hc hg
  filter_upwards [hb] with t h
  have H := neg_le_abs (f t * g t)
  rw [abs_mul] at H
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (f t))]

end CSA
end

```

</details>

## The first row

**Sources** · [Karagodin, Polyanskiy and Rigollet, Appendix B.1](https://arxiv.org/pdf/2411.04990#page=14) · [Yi, Lemma 2.1](https://arxiv.org/pdf/2611.39030#page=4)

The aligned first token starts with $u(0)>0$ and $z_a(0)=0$ whenever $\mu_a=\lambda$. There are no earlier terms, so $q=1$, $H=G_a=0$. Hence

$$
 \alpha=\lambda u^2+\sum_a\mu_a z_a^2
 \le\lambda u^2+\sum_a\lambda z_a^2
 =\lambda(u^2+\sum_a z_a^2)=\lambda.
$$

Now $(u^2)'=2uu'=2(\lambda-\alpha)u^2\ge0$, so $u^2(t)\ge u^2(0)>0$. A continuous function changing sign takes the intermediate value zero. Thus $u$ stays positive. Our quotient calculation gives $v_a'=(\mu_a-\lambda)v_a$. The formal proof splits into two cases.

- If $\mu_a=\lambda$, then $v_a'=0$ and $(-v_a)'=0$. Each function is nondecreasing by the mean value theorem. Thus $v_a(t)\ge v_a(0)$ and $-v_a(t)\ge-v_a(0)$. Together they give $v_a(t)=v_a(0)=z_a(0)/(-u(0))=0$.
- If $\mu_a<\lambda$, use the damping estimate just proved. Set $f=v_a$, $c=\lambda-\mu_a>0$, $b=\mu_a-\lambda=-c$ and $g=0$. These give $f'=bf+g$ with $g$ fast. Thus $v_a$ is fast.

Now $|z_a|=|(-u)v_a|=|u|\,|v_a|\le |v_a|$ is fast. Each $z_a^2$ tends to zero and the sum is finite. Since $u>0$,

$$
 u=\sqrt{u^2}=\sqrt{1-\sum_a z_a^2}
 \longrightarrow \sqrt{1-\sum_a0}=1 .
$$

**Sources** · [Sign from continuity](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Topology/Order/IntermediateValue.lean#L527-L540) · [First-token proof](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1821-L1916) · [Damping with zero error](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L600-L608)

The derivative sign above comes from $u'=\lambda u-\alpha u=(\lambda-\alpha)u$, so $uu'=(\lambda-\alpha)u^2$. For any $t>0$, the mean value theorem gives $u(t)^2-u(0)^2=2t u(s)u'(s)\ge0$ for some $s$ between $0$ and $t$. If $u(t)\le0$ while $u(0)>0$, continuity would give some $s$ with $u(s)=0$, which violates $u(s)^2\ge u(0)^2>0$. This proves positivity on the whole half-line, justifying every use of the quotient rule for this row.

<details>
<summary>Lean 4 · Proof for the empty prefix · SymmetricConjecture2.lean 1821–1916</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1821-L1916)

```lean
/-! ## 15. The first token in an aligned eigenbasis -/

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

theorem monoHalf {f d : ℝ → ℝ} (hd : ∀ t ≥ 0, HasDerivAt f (d t) t)
    (hp : ∀ t ≥ 0, 0 ≤ d t) (t : ℝ) (ht : 0 ≤ t) : f 0 ≤ f t := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    ?_ (left_mem_Ici) ht ht
  intro s hs
  rw [(hd s (interior_subset hs)).deriv]
  exact hp s (interior_subset hs)

theorem posHalf {f d : ℝ → ℝ} (hd : ∀ t ≥ 0, HasDerivAt f (d t) t)
    (hp : ∀ t ≥ 0, 0 ≤ f t * d t) (h0 : 0 < f 0) (t : ℝ) (ht : 0 ≤ t) : 0 < f t := by
  by_contra! h
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht
    (show ContinuousOn f (Icc 0 t) from fun s hs => (hd _ hs.1).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Icc (f t) (f 0) from ⟨h,h0.le⟩)
  have H := monoHalf (fun t ht => (hd t ht).mul (hd t ht)) (fun t ht => by nlinarith [hp t ht]) s hs.1
  simp only [Pi.mul_apply,he] at H
  nlinarith

def EmptyPrefix (ι : Type) : ℝ → Fin 0 → Pt ι := fun _ _ => pole
def Oriented (N : Net ι) (u : Pt ι) := 0 < u.1 ∧ ∀ i, N.μ i = N.lam → u.2 i = 0

theorem first (r : Row N (EmptyPrefix ι) x) (h0 : Oriented N (x 0)) : Good x := by
  have he (t : ℝ) : N.q (EmptyPrefix ι t,x t) = 1 := by
    simp [Net.q, Net.den, (exp_pos _).ne']
  have hu : ∀ t ≥ 0, 0 < (x t).1 := by
    apply posHalf r.du _ h0.1
    intro t ht
    let a := (EmptyPrefix ι t,x t)
    have hα : N.radial a ≤ N.lam := by
      calc
        _ = N.lam * ((x t).1)^2 + ∑ i, N.μ i * ((x t).2 i)^2 := by
          simp [Net.radial,Net.U,Net.Z,Net.G,Net.H,a,he]
          congr 1
          · ring
          · apply Finset.sum_congr rfl
            intro i _
            ring
        _ ≤ N.lam * ((x t).1)^2 + ∑ i, N.lam * ((x t).2 i)^2 :=
          add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (N.le i) (sq_nonneg _))
        _ = _ := by rw [← Finset.mul_sum,← mul_add,r.unit _ ht,mul_one]
    change 0 ≤ (x t).1 * (N.U a - N.radial a * (x t).1)
    rw [show N.U a = N.lam * (x t).1 by simp [Net.U,Net.H,a,he]]
    nlinarith [mul_nonneg (sub_nonneg.mpr hα) (sq_nonneg (x t).1)]
  have hz : ∀ i, Fast (fun t => (x t).2 i) := by
    intro i
    let f := fun t => slope (x t) i
    have d : ∀ t ≥ 0, HasDerivAt f ((N.μ i - N.lam) * f t + 0) t := by
      intro t ht
      simpa [f,coef,err,Net.H,Net.G,he] using (r.quot i t ht (hu t ht).ne')
    have hf : Fast f := by
      rcases (N.le i).eq_or_lt with e|e
      · have d0 : ∀ t ≥ 0, HasDerivAt f 0 t := by simpa [e] using d
        apply fast_zero.congr
        filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
        have h1 := monoHalf d0 (fun _ _ => le_rfl) _ ht
        have h2 := monoHalf (fun s hs => (d0 s hs).neg) (fun _ _ => by simp) _ ht
        have ez : f 0 = 0 := by simp [f,slope,h0.2 i e]
        change 0 = f t
        simp only [Pi.neg_apply] at h2
        linarith
      · exact fast_stable_eq (b := fun _ => N.μ i - N.lam) fast_zero
          ((eventually_ge_atTop (0:ℝ)).mono d) (sub_pos.mpr e) (Eventually.of_forall fun _ => by linarith)
    apply (hf.bmul (g := fun t => -(x t).1)
      ⟨1,(eventually_ge_atTop (0:ℝ)).mono fun _ ht => by rw [abs_neg]; exact (r.unit _ ht).fst⟩).congr
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp only [f,slope]; field_simp [(hu t ht).ne']
  refine ⟨r.unit,?_,hz⟩
  have hz' : Tendsto (fun t => ∑ i, ((x t).2 i)^2) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun i _ => (hz i).zero.pow 2)
  have h : Tendsto (fun t => (x t).1) atTop (𝓝 1) := by
    have hs := ((tendsto_const_nhds (x := (1:ℝ))).sub hz').sqrt
    simp only [sub_zero, Real.sqrt_one] at hs
    apply hs.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [← eq_sub_of_add_eq (r.unit _ ht),Real.sqrt_sq (hu _ ht).le]
  exact h.prodMk_nhds (tendsto_pi_nhds.mpr fun i => (hz i).zero)
end CSA
end

```

</details>

## The next row has to choose a side

**Sources** · [Yi, Lemma B.1](https://arxiv.org/pdf/2611.39030#page=15) · [Yi, Theorems 6.4 and 6.5](https://arxiv.org/pdf/2611.39030#page=12)

Take a nonempty good prefix. Write $b=\lambda q-\alpha$, so $u'=bu+H$. We have eventually $|b|\le B$ and $H\ge h>0$. Put $a=h/[2(B+1)]$. When $|u|\le a$,

$$
 u'\ge -|b||u|+h\ge -Ba+h\ge -(B+1)a+h=h/2.
$$

If $u>-a$ never occurs sufficiently late, then eventually $u\le-a$. Otherwise the lower barrier prevents any late return below $-a$ after an upward visit. If $u$ then stayed below $a$, it would have a fixed positive drift forever. Hence it reaches $a$ and cannot return below it. This proves an eventual separation from zero on either side.

More explicitly, $B\ge0$ can be taken to be the absolute value of any eventual bound. From $a=h/[2(B+1)]$ obtain $(B+1)a=h/2$. Within the band $|u|\le a$ we have $bu\ge-|bu|=-|b||u|\ge-Ba$. The lower bound on $u'$ therefore holds at both boundary levels. If values above $-a$ occur arbitrarily late, apply the lower barrier and then suppose values above $a$ cease. We would have $-a\le u\le a$ on an entire tail and hence $u'\ge h/2$ there. For $t>T+4/h$ the mean value theorem gives $u(t)-u(T)\ge(h/2)(t-T)>2$, impossible for a unit vector. Thus values above $a$ occur arbitrarily late and the upper barrier applies.

<details>
<summary>Lean 4 · Scalar separation from zero · SymmetricConjecture2.lean 1086–1124</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1086-L1124)

```lean
/-! ## 8. Hemisphere dichotomy for a single causal row -/

noncomputable section
open Filter Topology Set Real
namespace CSA
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped ContDiff
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {N : Net ι} {y : ℝ → κ → Pt ι} {x : ℝ → Pt ι}

theorem splitSign {u b h : ℝ → ℝ} (hu : Bdd u) (hb : Bdd b)
    (hd : Tail (fun t => HasDerivAt u (b t * u t + h t) t))
    {c : ℝ} (hc : 0 < c) (hh : Tail (fun t => c ≤ h t)) :
    ∃ a > 0, Tail (fun t => a ≤ u t) ∨ Tail (fun t => u t ≤ -a) := by
  obtain ⟨B,hB⟩ := hb
  let a := (c / 2) / (|B| + 1)
  have ha : 0 < a := by unfold a; positivity
  have E : (|B|+1) * a = c/2 := by unfold a; field_simp
  have hg : Tail (fun t => |u t| ≤ a → c/2 ≤ b t * u t + h t) := by
    filter_upwards [hB,hh] with t ht he H
    have H' := mul_le_mul (ht.trans (le_abs_self B)) H (abs_nonneg _) (abs_nonneg _)
    rw [← abs_mul] at H'
    linarith [(abs_le.mp H').1]
  refine ⟨a,ha,?_⟩
  by_cases hn : Often (fun t => -a < u t)
  · left
    have P := barrier hd (B := fun _ => -a) (D := fun _ => 0)
      (Eventually.of_forall fun _ => hasDerivAt_const _ _)
      (hg.mono fun _ h e => (half_pos hc).trans_le (h (by rw [e,abs_neg,abs_of_pos ha]))) hn
    apply barrier hd (D := fun _ => 0) (Eventually.of_forall fun _ => hasDerivAt_const _ _)
      (hg.mono fun _ h e => (half_pos hc).trans_le (h (by rw [e,abs_of_pos ha])))
    by_contra hf
    apply noDrift hu hd (half_pos hc)
    filter_upwards [P,hg,not_frequently.mp hf] with _ hl H hu'
    exact H (abs_le.mpr ⟨hl,le_of_not_gt hu'⟩)
  · exact Or.inr ((not_frequently.mp hn).mono fun _ ht => le_of_not_gt ht)

```

</details>

To use the scalar result in `Row.split` substitute $u$ for the function, $\lambda q-\alpha$ for its coefficient and $H$ for the added term. Unit length gives $|u|\le1$. Compactness bounds the coefficient, `Hpos` supplies a late positive lower bound on $H$, and expanding the velocity supplies the required derivative.

<details>
<summary>Lean 4 · Applying separation to a row · SymmetricConjecture2.lean 1156–1166</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1156-L1166)

```lean
variable [Nonempty κ]
theorem Row.split (r : Row N y x) (hy : Prior y) :
    ∃ a > 0, Tail (fun t => a ≤ (x t).1) ∨ Tail (fun t => (x t).1 ≤ -a) := by
  obtain ⟨c,hc,hh⟩ := N.Hpos hy r.unit
  apply splitSign ⟨1,(eventually_ge_atTop (0:ℝ)).mono fun _ ht => (r.unit _ ht).fst⟩
    (onBall (f := fun a => N.lam * N.q a - N.radial a)
      ((continuous_const.mul N.q_cd.continuous).sub N.radial_cd.continuous) (hy.ball r.unit)) _ hc hh
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  convert r.du t ht using 1
  simp only [Net.vel,Net.U]; ring

```

</details>

On the positive side $a\le u\le1$. Thus $c_j=(\mu_j-\lambda)q-H/u\le0-h=-h$. Also $|g_j|=|G_j|/u\le|G_j|/a$, which is fast. Damping gives fast $v_j$, hence fast $z_j=-uv_j$, and again $u=\sqrt{1-\sum_j z_j^2}\to1$. This proves that the positive row is good.

Since $\mu_j\le\lambda$ and $q>0$ the first term of $c_j$ is nonpositive. Dividing $H\ge h$ by $0<u\le1$ gives $H/u\ge H\ge h$, so $c_j\le-h$. The forcing bound multiplies a fast function by the fixed constant $1/a$. Finally $z_j=-uv_j$ and $|u|\le1$, so the product bound and the first-row square-root calculation apply without change. No estimate here uses the number of earlier rows beyond its being finite and positive.

<details>
<summary>Lean 4 · Positive-side convergence · SymmetricConjecture2.lean 1167–1199</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1167-L1199)

```lean
theorem Row.good (r : Row N y x) (hy : Prior y) {a : ℝ} (ha : 0 < a)
    (h : Tail (fun t => a ≤ (x t).1)) : Good x := by
  obtain ⟨c,hc,hh⟩ := N.Hpos hy r.unit
  have hi := invBdd ha (h.mono fun _ ht => ht.trans (le_abs_self _))
  have hz : ∀ i, Fast (fun t => (x t).2 i) := by
    intro i
    have H : Fast (fun t => slope (x t) i) := by
      apply fast_stable_eq (b := fun t => coef N i (y t,x t))
        ((N.Gfast hy r.unit i).bmul hi) _ hc
      · filter_upwards [h,hh,eventually_ge_atTop (0:ℝ)] with t ht hu ht'
        have hu' := (abs_le.mp (r.unit t ht').fst).2
        have h1 := one_div_le_one_div_of_le (ha.trans_le ht) hu'
        rw [div_one] at h1
        simp only [coef, div_neg, mul_neg]
        linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (N.le i)) (N.q_pos (y t,x t)).le,
          mul_le_mul hu h1 zero_le_one (hc.le.trans hu)]
      · filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t ht ht'
        exact r.quot _ _ ht' (ha.trans_le ht).ne'
    apply (H.bmul (g := fun t => -(x t).1)
      ⟨1,(eventually_ge_atTop (0:ℝ)).mono fun _ ht => by rw [abs_neg]; exact (r.unit _ ht).fst⟩).congr
    filter_upwards [h] with t ht
    simp only [slope]; field_simp [(ha.trans_le ht).ne']
  refine ⟨r.unit,?_,hz⟩
  have hz' : Tendsto (fun t => ∑ i, ((x t).2 i)^2) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun i _ => (hz i).zero.pow 2)
  have hu : Tendsto (fun t => (x t).1) atTop (𝓝 1) := by
    have hs := ((tendsto_const_nhds (x := (1:ℝ))).sub hz').sqrt
    simp only [sub_zero, Real.sqrt_one] at hs
    apply hs.congr'
    filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t ht ht'
    rw [← eq_sub_of_add_eq (r.unit _ ht'),Real.sqrt_sq (ha.le.trans ht)]
  exact hu.prodMk_nhds (tendsto_pi_nhds.mpr fun i => (hz i).zero)

```

</details>

On the negative side $-u\ge a$. The same calculation now has $+H/(-u)$ in place of $-H/u$. The sign can vary with both time and coordinate. To see why convergence still follows we need to track which group of coordinates is large.

---

[All chapters](README.md) · [Previous](02-flow.md) · [Next](04-limits.md) · [Printable guide](consensus-guide.pdf)
