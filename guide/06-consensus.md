[All chapters](README.md) · [Previous](05-volume.md) · [Next](07-deepmind.md) · [Printable guide](consensus-guide.pdf)

# From one row to all tokens

## A test using only integer times

**Sources** · [Mathematics in Lean, sequences and limits](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html)

The problem is to combine the one-row results without choosing a different exceptional set for every possible prefix and then taking an uncountable union. We also need a measurable statement. The following test uses just countably many observations. We prove it by **induction**. Check the first row and then show that, whenever all rows before one position satisfy a property, that position satisfies it too. Repeating this step reaches every position in a finite list.

**Sources** · [Natural-number visit test](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2267-L2318) · [Countable unions and intersections](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/MeasurableSpace/Defs.lean#L101-L136)

A nonnegative integer is one of $0,1,2,\ldots$. There is such an integer above any fixed real number. Thus taking measurements at integer times lets us check for arbitrarily late observations with only countably many tests. The index $i$ again means a token. In this chapter the token path $x_i(t)$ is already written in the chosen eigenbasis, before the reflection.

Let $X$ be a full solution. Let $M$ be the reflection determined by its first initial token, and $a_i(t)$ the first coordinate of $Mx_i(t)$. Say row $i$ is **seen** if

$$
 \text{for every integer } k\ge0 \text{ there is an integer } l\ge0
 \text{ with } a_i(k+l)>0.
$$

A good aligned row is seen because $a_i(t)\to1$. Conversely, assume the first top projection is nonzero and every row through $i$ is seen. The first is good by the first-row proof. Assume all earlier aligned rows are good. The classification gives goodness or an eventually negative first coordinate. In the latter case choose an integer $k$ after that threshold. For every $l\ge0$, $a_i(k+l)<0$, contradicting the test. This induction proves goodness. Positivity at one unspecified integer does not tell us whether the observation comes after the threshold used in the capture argument.

Check the first implication with an explicit tolerance. If $a_i(t)\to1$, choose $T$ so that $|a_i(t)-1|<1/2$ for all $t\ge T$. Then $a_i(t)>1/2>0$. Given $k$, choose an integer $l\ge\max(0,T-k)$. This ensures $k+l\ge T$. Conversely suppose the negative alternative starts at $T$ and choose an integer $k\ge T$. Then $a_i(k+l)<0$ for every $l\ge0$. This violates the requirement for that particular $k$. The induction only uses the classification after the earlier rows are already good.

<details>
<summary>Lean 4 · The integer test and induction from visits · SymmetricConjecture2.lean 2267–2318</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2267-L2318)

```lean
/-! ## 19. A countable measurable test for the correct hemisphere -/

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

def rotPath (w : Pt ι) (X : ℝ → Config ι n) (i : Fin (n+1)) :=
  fun t => mirror w (X t i)
def Seen (w : Pt ι) (X : ℝ → Config ι n) (i : Fin (n+1)) : Prop :=
  ∀ k : ℕ, ∃ l : ℕ, 0 < (rotPath w X i ((k+l : ℕ) : ℝ)).1
theorem seenGood {w : Pt ι} {i : Fin (n+1)} (h : Good (rotPath w X i)) :
    Seen w X i := by
  have H := (continuous_fst.tendsto _ |>.comp h.lim).eventually_const_lt
    (by norm_num [pole] : (0:ℝ) < (pole : Pt ι).1)
  obtain ⟨t,ht⟩ := eventually_atTop.mp H
  obtain ⟨m,hm⟩ := exists_nat_gt t
  exact fun k => ⟨m,ht _ (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) k)])⟩

theorem firstGood (h : System N X) (h0 : lead N (X 0 0) ≠ 0) :
    Good (rotPath (axis N (X 0 0)) X 0) := by
  have r := (h 0).rotate (axis_top N (X 0 0))
  apply first (N := turn N (axis N (X 0 0))) (r.replace (u := EmptyPrefix ι)
    (fun _ _ => funext fun i => Fin.elim0 i))
  exact oriented _ _ h0

theorem fromSeen (h : System N X) (h0 : lead N (X 0 0) ≠ 0)
    (i : Fin (n+1)) (p : ∀ j ≤ i, Seen (axis N (X 0 0)) X j) :
    Good (rotPath (axis N (X 0 0)) X i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hz : 0 = i
    · subst i; exact firstGood h h0
    haveI : Nonempty (Fin i.val) := ⟨⟨0,Fin.pos_of_ne_zero (Ne.symm hz)⟩⟩
    let w := axis N (X 0 0)
    have hy : Prior (fun t j => mirror w (history X i t j)) := fun j =>
      ih _ (earlier _ _) (fun k hk => p k (hk.trans (earlier _ _).le))
    rcases ((h i).rotate (axis_top _ _)).classify hy with g|⟨hn,_⟩
    · exact g
    obtain ⟨t,ht⟩ := eventually_atTop.mp hn
    obtain ⟨k,hk⟩ := exists_nat_gt t
    obtain ⟨l,hl⟩ := p i le_rfl k
    exact (hl.not_ge (ht _ (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) l)])).le).elim

```

</details>

## Constructing a measurable family

**Sources** · [continuous dependence](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/ODE/Gronwall.lean#L198) · [Tao, §1.4, measurable functions](https://terrytao.wordpress.com/wp-content/uploads/2012/12/gsm-126-tao5-measure-book.pdf)

A **raw** vector $a$ is an arbitrary coordinate vector before imposing unit length. Define
$\operatorname{seed}(a)=a/\|a\|$ for $a\ne0$, and $\operatorname{seed}(0)=e$, using Euclidean length. Each seed is unit. For nonzero $a$, $\|a\|\operatorname{seed}(a)=a$ and at zero $0\operatorname{seed}(0)=0$. Applying the rule twice changes nothing because a unit vector has length one. The map is continuous away from zero and defined separately on a measurable singleton, so it is measurable. Lean chooses one solution starting from each seeded configuration. Uniqueness has already fixed its values for nonnegative times.

**Sources** · [The seed at zero and away from zero](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2677-L2707) · [The measurable sets on a space](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/MeasurableSpace/Defs.lean#L45-L68)

For $a\ne0$, set $r=\|a\|_2>0$. Then

$$
 \|\operatorname{seed}(a)\|_2=\|(1/r)a\|_2
   =(1/r)\|a\|_2=r/r=1,\qquad
 r\operatorname{seed}(a)=r(1/r)a=a .
$$

At zero the chosen pole $e$ has length one and $0e=0$. Thus the identity $r\operatorname{seed}(a)=a$ holds in both cases. Calling the seed rule again divides a vector of length one by one. A singleton is a set containing just one point. For an open set $U$ the preimage under the seed rule consists of the continuous preimage in the open region $a\ne0$, plus the singleton $\{0\}$ if $e\in U$. Both pieces are measurable, as is their union.

<details>
<summary>Lean 4 · The direction chosen for each raw vector · SymmetricConjecture2.lean 2677–2707</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2677-L2707)

```lean
open Classical in
def seed (x : Pt ι) : Pt ι := if x = 0 then pole else (radius x)⁻¹ • x
theorem seed_ray (x : Pt ι) : ∃ r : ℝ, r • seed x = x := by
  by_cases hx : x = 0
  · exact ⟨0,by simp [hx]⟩
  have hp : radius x ≠ 0 := (Real.sqrt_pos.mpr (ip_pos hx)).ne'
  exact ⟨radius x,by rw [seed,if_neg hx,smul_inv_smul₀ hp]⟩
theorem seed_unit (x : Pt ι) : UnitPt (seed x) := by
  unfold UnitPt
  rw [← ip_self]
  by_cases hx : x = 0
  · simp [hx,seed,pole,ip]
  have hp := ip_pos hx
  have h : radius x ^ 2 = ip x x := Real.sq_sqrt hp.le
  rw [seed,if_neg hx,ip_smul,ip_smul',← mul_assoc,← sq,inv_pow,h,inv_mul_cancel₀ hp.ne']
theorem UnitPt.seed_eq {x : Pt ι} (hx : UnitPt x) : seed x = x := by
  have hn : x ≠ 0 := by intro e; simp [UnitPt,e] at hx
  rw [seed,if_neg hn,radius,ip_self,hx,Real.sqrt_one, inv_one,one_smul]
theorem seed_meas : Measurable (@seed ι _) := by
  unfold seed radius
  apply Measurable.ite (measurableSet_singleton _) measurable_const
  exact (ip_cont.measurable.comp (measurable_id.prodMk measurable_id)).sqrt.inv.smul measurable_id

def solution (N : Net ι) (u : Config ι n) : ℝ → Config ι n :=
  (system_exists N (fun i => seed (u i)) (fun _ => seed_unit _)).choose
theorem solve (N : Net ι) (n : ℕ) : Runs N seed (solution (n := n) N) where
  meas := seed_meas
  ray := seed_ray
  init u i := congrFun (system_exists N (fun i => seed (u i)) (fun _ => seed_unit _)).choose_spec.1 i
  ode u := (system_exists N (fun i => seed (u i)) (fun _ => seed_unit _)).choose_spec.2

```

</details>

A `Runs` record packages a measurable initialization rule giving a direction on the same line as the raw vector, a map from starts to paths, and evidence of the start and the equations. To see why evaluation at $T\ge0$ is measurable, factor it through the actual seeded initial configuration. On the set of possible initial configurations choose one raw preimage for each. The map sending that configuration to its value at $T$ is Lipschitz by the distance estimate, independent of the choice of preimage since equal starts have zero distance. Composing this continuous map with measurable initialization gives the desired measurable evaluation. No measurability of the arbitrary choice of representatives is needed.

Here is the factorization explicitly. Write $f(u)$ for the seeded list, $F(u,T)$ for the solution at time $T$, and $S$ for the image of $f$. For $p\in S$ choose an input $k(p)$ with $f(k(p))=p$. Put $g(p)=F(k(p),T)$. With the constant $C=e^{KT}$ from Chapter 2,

$$
\begin{aligned}
 \|g(p)-g(q)\|
 &\le C\|f(k(p))-f(k(q))\|=C\|p-q\|,\\
 \|F(u,T)-g(f(u))\|
 &\le C\|f(u)-f(k(f(u)))\|=C\|f(u)-f(u)\|=0 .
\end{aligned}
$$

The first line proves continuity of $g$ on $S$. The second proves $F(u,T)=g(f(u))$. For any measurable output set, first take its preimage under $g$ and then under $f$. This is a measurable set. The choice function $k$ need never appear in these two preimage operations.

<details>
<summary>Lean 4 · Fixed-time evaluation · SymmetricConjecture2.lean 2319–2350</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2319-L2350)

```lean
abbrev Batch (ι : Type) (n : ℕ) := Config ι n → ℝ → Config ι n
structure Runs (N : Net ι) (s : Pt ι → Pt ι) (F : Batch ι n) : Prop where
  meas : Measurable s
  ray : ∀ a, ∃ r : ℝ, r • s a = a
  init : ∀ u i, F u 0 i = s (u i)
  ode : ∀ u, System N (F u)
variable {s : Pt ι → Pt ι} {F : Batch ι n}

theorem Runs.eval (h : Runs N s F) (T : ℝ) (hT : 0 ≤ T) : Measurable (fun u => F u T) := by
  obtain ⟨C,hC,hc⟩ := dep N n hT
  let f := fun u => F u 0
  have m : Measurable f := measurable_pi_lambda _ fun i => by
    simp only [f,h.init]
    exact h.meas.comp (measurable_pi_apply i)
  let inv := fun p : Set.range f => p.property.choose
  have hi (p : Set.range f) : F (inv p) 0 = p.val := p.property.choose_spec
  let g := fun p : Set.range f => F (inv p) T
  have hg : LipschitzWith ⟨C,hC.le⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    have H := hc _ _ (h.ode (inv p)) (h.ode (inv q))
    rw [hi,hi] at H
    exact H
  have hm := hg.continuous.measurable.comp
    (m.subtype_mk (h := fun u => show f u ∈ Set.range f from ⟨u,rfl⟩))
  convert hm using 1
  funext u
  let p : Set.range f := ⟨f u,u,rfl⟩
  have H := hc _ _ (h.ode u) (h.ode (inv p))
  rw [hi,show p.val = F u 0 from rfl,dist_self,mul_zero] at H
  exact dist_le_zero.mp H

```

</details>

For each fixed $k,l$, the condition $a_i(k+l)>0$ is measurable. The reflection uses sums, products and a quotient with the zero case defined separately, all applied to measurable evaluations. Taking the union over $l$ and the intersection over $k$ gives the event `Visit`. A countable union represents “some” and a countable intersection represents “every.”

Put $A_{kl}=\{u:a_i(k+l)>0\}$, with the dependence on raw list $u$ understood. Then

$$
 \operatorname{Visit}_i=\bigcap_{k\ge0}\ \bigcup_{l\ge0} A_{kl},
 \qquad
 \operatorname{Visit}_i^{\,c}=\bigcup_{k\ge0}\ \bigcap_{l\ge0} A_{kl}^{\,c}.
$$

Here $\bigcap$ takes the intersection of the indicated sets, $\bigcup$ their union, and superscript $c$ means complement. Membership in the first expression permits $l$ to depend on $k$. Failure means one $k$ for which every $l$ fails. Countability is essential because the collection of measurable sets is closed under these operations for countable lists. The event has been described entirely by evaluations at fixed times.

<details>
<summary>Lean 4 · Measurability of the visit event · SymmetricConjecture2.lean 2351–2379</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2351-L2379)

```lean
def Visit (N : Net ι) (F : Batch ι n) (u : Config ι n) (i : Fin (n+1)) :=
  Seen (axis N (F u 0 0)) (F u) i
theorem Runs.visit (h : Runs N s F) (i : Fin (n+1)) :
    MeasurableSet {u | Visit N F u i} := by
  unfold Visit Seen
  simp only [setOf_forall,setOf_exists]
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iUnion
  intro l
  have h1 : Measurable (fun u => F u 0 0) := (measurable_pi_apply _).comp (h.eval 0 le_rfl)
  have h2 : Measurable (fun u => F u ((k+l : ℕ) : ℝ) i) :=
    (measurable_pi_apply _).comp (h.eval _ (by positivity))
  have hl : Continuous (lead N) := by
    apply Continuous.prodMk continuous_fst
    apply continuous_pi
    intro j
    by_cases e : N.μ j = N.lam <;> simp only [e,if_true,if_false] <;> fun_prop
  have ax : Measurable (fun u => axis N (F u 0 0)) := by
    have hm := hl.measurable.comp h1
    unfold axis radius
    exact hm.sub ((ip_cont.measurable.comp (hm.prodMk hm)).sqrt.smul measurable_const)
  apply measurableSet_lt measurable_const
  have m := (@ip_cont ι _).measurable
  exact (h2.sub ((((measurable_const (a := (2:ℝ))).mul (m.comp (ax.prodMk h2))).div
    (m.comp (ax.prodMk ax))).smul ax)).fst
end CSA
end

```

</details>

## Holding the earlier paths fixed

**Sources** · [Tao, Corollary 1.7.19](https://terrytao.wordpress.com/wp-content/uploads/2012/12/gsm-126-tao5-measure-book.pdf#page=219) · [Corollary 1.7.23](https://terrytao.wordpress.com/wp-content/uploads/2012/12/gsm-126-tao5-measure-book.pdf#page=222) · [almost everywhere on a product](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/Prod.lean#L403) · [Order of almost-everywhere quantifiers](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/Prod.lean#L664) · [Position of the variable coordinate](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Constructions/Pi.lean#L785) · [Meaning of almost everywhere](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/OuterMeasure/AE.lean#L73)

A **section** or **slice** at fixed earlier and later inputs is the set of possible values of the one remaining input that make an event true. For three tokens, varying the middle one with fixed outside inputs $(a,c)$ gives the section $\{b:(a,b,c)\in E\}$ of an event $E$. Integrating the sizes of these sections gives the size of the event. In this context an integral with respect to a measure sums values weighted by the sizes of the sets on which they occur. In particular the integral of a function equal to zero everywhere is zero, even on a space of infinite volume.

The **product measure** `Law` is the volume on lists obtained by multiplying the individual volumes on sets of separate coordinate restrictions. Such sets are called **rectangles**, even in higher dimensions. These volumes can be infinite. Each space is a countable union of finite-volume balls, a property called **sigma finiteness**. This is the size hypothesis we need to use the product integration theorem. In Lean `∀ᵐ u ∂μ, P u` says that $P$ holds outside a $\mu$-null set. We use **Fubini's theorem** in its null-set form. If a measurable failure event has a null section in one coordinate for each fixed choice of all the others, its product measure is zero. For example, a diagonal in a square has only one point on each vertical line and consequently zero area. The operation `place` puts the variable vector back in position $i$ among the fixed other ones. Reordering the coordinates preserves the product law.

Let $v$ be the other inputs and $a$ the varying one. For a measurable failure event $E$, let $E_v=\{a:\operatorname{place}(i,v,a)\in E\}$. If $\mu(E_v)=0$ for every $v$, and $\nu$ is the product measure on the other inputs, the theorem gives

$$
 \operatorname{Law}(E)=\int\mu(E_v)\,d\nu(v)=\int0\,d\nu(v)=0.
$$

Lean moves position $i$ to the first slot and puts the others in the remaining slots. On a rectangle this preserves the product since $\prod_j\mu(B_j)=\mu(B_i)\prod_{j\ne i}\mu(B_j)$. Equality on rectangles gives the whole measure identity. The two almost-everywhere quantifiers may then be interchanged for this measurable event. This explains the two product-measure lemmas in `by_slices`.

<details>
<summary>Lean 4 · Inserting one coordinate and applying Fubini · SymmetricConjecture2.lean 1940–1963</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1940-L1963)

```lean
def place (i : Fin (n+1)) (v : Fin n → Pt ι) (u : Pt ι) : Config ι n :=
  i.insertNth (α := fun _ => Pt ι) u v

omit [Fintype ι] in
theorem place_here (i : Fin (n+1)) (v : Fin n → Pt ι) (u : Pt ι) : place i v u i = u :=
  Fin.insertNth_apply_same (α := fun _ => Pt ι) _ _ _
omit [Fintype ι] in
theorem place_away {i j : Fin (n+1)} (v : Fin n → Pt ι) (u w : Pt ι) (h : j ≠ i) :
    place i v u j = place i v w j := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  simp [place]
theorem by_slices (i : Fin (n+1)) {P : Config ι n → Prop}
    (hm : MeasurableSet {u | P u})
    (h : ∀ v, ∀ᵐ u ∂Leb ι, P (place i v u)) :
    ∀ᵐ u ∂Law ι n, P u := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => Pt ι) i
  have he : MeasurePreserving e (Law ι n) ((Leb ι).prod (Measure.pi fun _ : Fin n => Leb ι)) :=
    measurePreserving_piFinSuccAbove (fun _ => Leb ι) i
  have H : ∀ᵐ z ∂((Leb ι).prod (Measure.pi fun _ : Fin n => Leb ι)), P (e.symm z) := by
    apply (Measure.ae_prod_iff_ae_ae (e.symm.measurable hm)).mpr
    apply (Measure.ae_ae_comm (p := fun u v => P (e.symm (u,v))) (e.symm.measurable hm)).mpr
    exact Eventually.of_forall h
  simpa only [e.symm_apply_apply] using he.quasiMeasurePreserving.ae H

```

</details>

## The exceptional set can depend on the earlier rows

**Sources** · [Initial projection test](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2380-L2431) · [Reflection of null sets](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2253-L2266) · [Conditional row estimate](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2432-L2462)

All the exceptional sets in Chapter 5 were for one fixed earlier history. A family indexed by every possible history could have an uncountable union. Instead we apply the section calculation to a single measurable event in the full product. We first need one condition that guarantees the reflection is defined by a nonzero leading projection. A **hyperplane** here is a space described by one independent linear equation, for instance “coordinate one is zero.”

First remove raw draws where the first coordinate of the first token is zero. This hyperplane is null. All its differences also have first coordinate zero, so they omit arbitrarily small positive multiples of $e$, contradicting Steinhaus if its volume were positive. Fubini transfers this to lists. The remaining condition is slightly stronger than nonzero leading projection. If the seed's leading projection vanished, its first coordinate would vanish. Multiplication by the scalar recovering the raw vector would make the raw first coordinate zero too.

<details>
<summary>Lean 4 · A sufficient condition for a nonzero leading projection · SymmetricConjecture2.lean 2380–2431</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2380-L2431)

```lean
/-! ## 20. Almost sure consensus in a fixed eigenbasis -/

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

variable {s : Pt ι → Pt ι} {F : Batch ι n}

theorem generic : ∀ᵐ a ∂Leb ι, a.1 ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  apply null_diff continuous_fst
  · intro a ha b hb
    change a.1 = 0 at ha
    change b.1 = 0 at hb
    simp [ha,hb]
  have ht : Tendsto (fun r : ℝ => r • (pole : Pt ι)) (𝓝[>] 0) (𝓝 (0:Pt ι)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.smul (continuous_const (y := (pole : Pt ι))) |>.tendsto (0:ℝ)) (s := Ioi 0))
  intro e
  obtain ⟨r,he,hr⟩ := ((ht.eventually e).and
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)).exists
  apply he
  simpa [pole] using hr

theorem genericConfig : ∀ᵐ u ∂Law ι n, (u 0).1 ≠ 0 := by
  apply by_slices 0
  · exact (measurableSet_eq_fun (measurable_pi_apply (0:Fin (n+1))).fst measurable_const).compl
  · intro v; simpa only [place_here] using (@generic ι _)

theorem Runs.leads (h : Runs N s F) {u : Config ι n} (hu : (u 0).1 ≠ 0) :
    lead N (F u 0 0) ≠ 0 := by
  obtain ⟨r,hr⟩ := h.ray (u 0)
  rw [h.init]
  intro e
  have H : (s (u 0)).1 = 0 := congrArg Prod.fst e
  apply hu
  have G := congrArg Prod.fst hr
  simpa [H] using G.symm

def Eligible (N : Net ι) (F : Batch ι n) (i : Fin (n+1)) (u : Config ι n) :=
  (u 0).1 ≠ 0 ∧ ∀ j < i, Visit N F u j

```

</details>

Reflections preserve null sets. In fact $M$ and its inverse are the same linear map, hence Lipschitz. Thus the raw-vector conclusion of `one_more` holds after applying a **fixed** reflection to the variable vector.

For any **fixed** reflection $M$, $M^{-1}=M$. If $S$ is a set of bad reflected starts then $\{a:Ma\in S\}=M(S)$. Indeed $Ma\in S$ implies $a=M(Ma)\in M(S)$, and $a=Mb$ with $b\in S$ implies $Ma=b\in S$. The reflection is a linear map in finite dimensions and has a Lipschitz bound. Even in the maximum norm, Chapter 2 gives

$$
 \|Ma-Mb\|_\infty\le\|M(a-b)\|_2
   =\|a-b\|_2\le\sqrt d\,\|a-b\|_\infty .
$$

The null-image estimate of Chapter 5 now makes the preimage null. This works while varying a later row because the first token, and hence $M$, has been held fixed.

<details>
<summary>Lean 4 · Almost-everywhere properties under reflection · SymmetricConjecture2.lean 2253–2266</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2253-L2266)

```lean
theorem ae_mirror (w : Pt ι) {P : Pt ι → Prop} (h : ∀ᵐ u ∂Leb ι, P u) :
    ∀ᵐ u ∂Leb ι, P (mirror w u) := by
  rw [ae_iff] at h ⊢
  have G := (mirror w).lipschitz.lipschitzOnWith (s := {u | ¬P u})
  apply measure_mono_null (t := mirror w '' {u | ¬P u})
  · intro u hu
    exact ⟨mirror w u,hu,mirror_twice _ _⟩
  apply le_zero_iff.mp
  apply le_trans (G.hausdorffMeasure_image_le (by positivity))
  rw [show μH[Module.finrank ℝ (Pt ι)] {u | ¬P u} = 0 from h,mul_zero]

end CSA
end

```

</details>

For an index $i$, call a list **eligible** when the first raw coordinate above is nonzero and all positions $j<i$ pass the visit test. For each fixed list of the other tokens we prove that, outside a null set of values at $i$, eligibility implies a visit at $i$.

1. If $i$ is first, the first-row argument gives the implication. If no eligible choice exists the implication is true for every choice.
2. Otherwise choose one eligible value at $i$. Use it to fix the reflected history of the earlier tokens. That history is good by the induction from visits.
3. Changing only token $i$ leaves the earlier initial values, the reflection, the transformed score, and the earlier paths unchanged by causality. We can therefore apply `one_more` with precisely this single history to almost every reflected raw vector.
4. If $r\,\operatorname{seed}(a)=a$, then $rM\operatorname{seed}(a)=M(r\operatorname{seed}(a))=Ma$. This is exactly the raw-vector hypothesis of `one_more`. The resulting row is good in the reflected coordinates and hence is seen.

To see the exact implication being proved, write $A$ for the nonzero first-coordinate event and $V_j$ for the visit event at position $j$. For any fixed $i$ the failure event is

$$
 E_i=A\cap\left(\bigcap_{j<i}V_j\right)\cap V_i^c .
$$

An intersection with no restrictions means the whole space. If $i=1$, the previous intersection has no terms, and $A$ already guarantees $V_1$. If $i>1$ and eligibility is impossible on a section, $(E_i)_v$ is empty there. Otherwise all eligible starts in that section use the very same earlier paths by causality. Chapter 5 bounds the section by the preimage of one null set under one fixed reflection. In all cases $\mu((E_i)_v)=0$.

<details>
<summary>Lean 4 · The fixed-prefix argument on one slice · SymmetricConjecture2.lean 2432–2462</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2432-L2462)

```lean
theorem Runs.slices (h : Runs N s F) (i : Fin (n+1)) (v : Fin n → Pt ι) :
    ∀ᵐ u ∂Leb ι, Eligible N F i (place i v u) → Visit N F (place i v u) i := by
  by_cases hz : 0 = i
  · subst i
    exact Eventually.of_forall fun _ hu => seenGood (firstGood (h.ode _) (h.leads hu.1))
  haveI : Nonempty (Fin i.val) := ⟨⟨0,Fin.pos_of_ne_zero (Ne.symm hz)⟩⟩
  by_cases e : ∃ a, Eligible N F i (place i v a)
  · obtain ⟨a,ha⟩ := e
    let A := F (place i v a)
    let w := axis N (A 0 0)
    let Y := fun t j => mirror w (history A i t j)
    have hw : TopVec N w := axis_top _ _
    have good : Prior Y := fun j => fromSeen (h.ode _) (h.leads ha.1) (before i j)
      (fun k hk => ha.2 k (hk.trans_lt (earlier _ _)))
    have prob := ae_mirror w (one_more (turn N w) good)
    filter_upwards [prob] with u hu _
    let B := F (place i v u)
    have agree : ∀ j < i, A 0 j = B 0 j := by
      intro j hj
      simp only [A,B,h.init,place_away v a u hj.ne]
    have eq := (h.ode (place i v a)).causal (h.ode (place i v u)) agree
    have row : Row (turn N w) Y (rotPath w B i) :=
      (((h.ode (place i v u)) i).replace eq).rotate hw
    obtain ⟨r,hr⟩ := h.ray u
    change Seen (axis N (B 0 0)) B i
    rw [← agree 0 (Fin.pos_of_ne_zero (Ne.symm hz))]
    apply seenGood
    apply hu _ row r
    simp only [rotPath,B,h.init,place_here,← map_smul,hr]
  · exact Eventually.of_forall fun u hu => (e ⟨u,hu⟩).elim

```

</details>

Failure of this implication is the measurable intersection of eligibility with failure of the current visit. Fubini removes the bad lists for each $i$, then a finite union removes all of them. Outside that union and the first-coordinate exception, start at row one. Its implication gives a visit. If all earlier rows were visited, the next is eligible, so it is visited as well. This gives `Runs.allVisits`. Undoing $M$ sends $e$ to the normalized leading projection and gives the coordinate-space limit. The file also records a direct corollary for the chosen solution on raw starts.

In formulas the full failure set is contained in $A^c\cup\bigcup_{i=1}^N E_i$. For a list in $A$ having a failed visit, take its first failed index $i$. All earlier visits hold, so the list lies in $E_i$. The bound on volume is

$$
 \operatorname{Law}\left(A^c\cup\bigcup_iE_i\right)
 \le\operatorname{Law}(A^c)+\sum_i\operatorname{Law}(E_i)=0+0=0.
$$

A finite union is enough even though the number of possible earlier paths is infinite. We have also kept the order of quantifiers. The matrices are fixed first, then the exceptional set is removed. We do not take a union over all possible real score matrices.

<details>
<summary>Lean 4 · Induction on the full product and undoing the reflection · SymmetricConjecture2.lean 2463–2500</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2463-L2500)

```lean
theorem Runs.allVisits (h : Runs N s F) :
    ∀ᵐ u ∂Law ι n, (u 0).1 ≠ 0 ∧ ∀ i, Visit N F u i := by
  have e : ∀ᵐ u ∂Law ι n, ∀ i, Eligible N F i u → Visit N F u i := by
    apply ae_all_iff.mpr
    intro i
    refine by_slices i ?_ (h.slices i)
    have hm : MeasurableSet {u : Config ι n | Eligible N F i u} := by
      change MeasurableSet ({u : Config ι n | (u 0).1 ≠ 0} ∩ {u | ∀ j < i, Visit N F u j})
      apply MeasurableSet.inter
      · exact (measurableSet_eq_fun (measurable_pi_apply (0:Fin (n+1))).fst measurable_const).compl
      · simp only [setOf_forall]
        exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => h.visit j
    simp only [imp_iff_not_or,setOf_or]
    exact hm.compl.union (h.visit i)
  filter_upwards [e,genericConfig] with u hu h0
  refine ⟨h0,?_⟩
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih => exact hu i ⟨h0,ih⟩

/-- Symmetric case in an arbitrary fixed orthonormal eigenbasis.
The measure is product full-dimensional Hausdorff measure on raw draws.
Inputs are put on the unit sphere by the per-token initialization map.
The exceptional set is allowed to depend on the score. -/
theorem symmetric_consensus (h : Runs N s F) :
    ∀ᵐ u ∂Law ι n, lead N (F u 0 0) ≠ 0 ∧
      ∀ i, Tendsto (fun t => F u t i) atTop (𝓝 (target N (F u 0 0))) := by
  filter_upwards [h.allVisits] with u hu
  have h0 := h.leads hu.1
  refine ⟨h0,fun i => ?_⟩
  let w := axis N (F u 0 0)
  have g := fromSeen (h.ode u) h0 i (fun j _ => hu.2 j)
  have ht := ((mirror w).continuous.tendsto pole).comp g.lim
  simpa only [Function.comp_def,rotPath,w,mirror_twice,reflect_pole N _ h0] using ht

end CSA
end

```

</details>

In `raw_consensus` take the specific family `solve N n`. Replacing the chosen solution at time zero with its defining initial value changes the first token in the target to `seed (u 0)`. The result still concerns raw draws. The next step moves it to the sphere.

<details>
<summary>Lean 4 · The raw-draw corollary · SymmetricConjecture2.lean 2708–2714</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2708-L2714)

```lean
theorem raw_consensus (N : Net ι) (n : ℕ) :
    ∀ᵐ u ∂Law ι n, lead N (seed (u 0)) ≠ 0 ∧
      ∀ i, Tendsto (fun t => solution N u t i) atTop (𝓝 (target N (seed (u 0)))) := by
  simpa only [(solve N n).init] using symmetric_consensus (solve N n)
end CSA
end

```

</details>

## Why a volume argument gives a surface result

**Sources** · [absolute continuity of Haar measures](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/Haar/Unique.lean#L917) · [radial formula](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L57) · [products of pushforwards](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Constructions/Pi.lean#L375) · [zero volume of a sphere](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L525)

A unit sphere itself has zero ambient volume. Restricting an arbitrary volume-null assertion to the sphere would prove nothing about the proportions of directions on that sphere. Instead, keep a whole interval of radii for every direction.

In the radial calculation and in the final normalization, every length is Euclidean. In particular $\|Rx\|$ denotes $\|Rx\|_2$, even though we used the maximum norm for distance estimates on coordinate lists. The **pushforward** of a measure $\mu$ by $R$, written $R_*\mu$, assigns to each measurable set the measure of the inputs sent into it. A **restriction** to a set counts just the inputs belonging to that set. Let $\mu$ be the additive Haar volume in the original space, $R$ the coordinate change, $\nu=R_*\mu$, and $D=\{z:0<\|z\|<1\}$ in Euclidean coordinates. Let $\sigma=\mu.\mathrm{toSphere}$. Its defining radial formula assigns to a measurable set of unit directions $S$ the number $d$ times the volume of $\{rx:x\in S,\;0<r<1\}$.

**Sources** · [Radial sets and direction measure](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L57-L86) · [Restricting a product](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Constructions/Pi.lean#L406) · [Pushforward and null events](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/Map.lean#L240)

In notation, $(R_*\mu)(B)=\mu(\{x:Rx\in B\})$ and $(\nu|_D)(B)=\nu(B\cap D)$. The range of the coordinate map on the whole space and its range on the sphere carry different measures, so we distinguish $R$ and its restriction `dir` when needed. The factor $d$ is part of Mathlib's definition of surface measure by cone volume. For example, when $d=2$, a set of directions whose sector occupies a quarter of the disk has mass $2$ times that sector area. The whole circle has mass $2$ times the disk area. Dividing the two masses cancels the factor $2$ and gives $1/4$.

For any measurable set $B$ of coordinate vectors and any input $x$ with $0<\|x\|<1$, $R(x/\|x\|)=Rx/\|Rx\|=\operatorname{seed}(Rx)$. Conversely $x=\|x\|(x/\|x\|)$, so the two descriptions give exactly the same set. We obtain

$$
\begin{aligned}
 (R_*\sigma)(B)
 &=d\,\mu\{x:0<\|x\|<1,\ R(x/\|x\|)\in B\}\\
 &=d\,\nu\{z:z\in D,\ \operatorname{seed}(z)\in B\}\\
 &=d\,(\operatorname{seed}_*(\nu|_D))(B).
\end{aligned}
$$

Here $R$ on unit directions is called `dir`. The vertical bar in $\nu|_D$ denotes restriction.

The equality of sets behind the first line has two directions. If $x=ru$, $\|u\|_2=1$ and $0<r<1$, then $\|x\|_2=|r|\|u\|_2=r$ and $x/\|x\|_2=ru/r=u$. Conversely, if $0<\|x\|_2<1$ put $r=\|x\|_2$ and $u=x/r$. Then $\|u\|_2=\|x\|_2/r=1$ and $ru=x$. The map $R$ satisfies
$R(x/r)=Rx/r=Rx/\|Rx\|_2$
because it is linear and preserves Euclidean lengths. Hence the condition on $R(u)$ is exactly the condition on $\operatorname{seed}(Rx)$. This proves both inclusions without evaluating a direction at the origin.

<details>
<summary>Lean 4 · The angular identity for one token · SymmetricConjecture2.lean 2715–2775</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2715-L2775)

```lean
/-! ## 23. Transfer from radial initializations to product surface measure -/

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
open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

abbrev Sph (E : Type) [NormedAddCommGroup E] := ↥(Metric.sphere (0:E) 1)
def ann (ι : Type) [Fintype ι] := {x : Pt ι | 0 < radius x ∧ radius x < 1}
def dir (R : E ≃L[ℝ] Pt ι) (x : Sph E) := R x.val
def coords (R : E ≃L[ℝ] Pt ι) (x : Fin (n+1) → Sph E) : Config ι n := fun i => dir R (x i)

omit [FiniteDimensional ℝ E] in
theorem angular (μ : Measure E) (R : E ≃L[ℝ] Pt ι) (hr : ∀ x, radius (R x) = ‖x‖) :
    μ.toSphere.map (dir R) =
      (Module.finrank ℝ E : ℝ≥0∞) • ((μ.map R).restrict (ann ι)).map seed := by
  ext s hs
  have hd : Measurable (dir R) := R.continuous.measurable.comp measurable_subtype_coe
  have hm : MeasurableSet (ann ι) := by
    have hh : Measurable (@radius ι _) :=
      (ip_cont.measurable.comp (measurable_id.prodMk measurable_id)).sqrt
    exact (measurableSet_lt measurable_const hh).inter (measurableSet_lt hh measurable_const)
  rw [Measure.map_apply hd hs,Measure.toSphere_apply' _ (hd hs),Measure.smul_apply,smul_eq_mul,
    Measure.map_apply seed_meas hs,Measure.restrict_apply (seed_meas hs),
    Measure.map_apply R.continuous.measurable ((seed_meas hs).inter hm)]
  congr 2
  ext x
  rw [Set.mem_smul,mem_preimage,mem_inter_iff,mem_preimage]
  constructor
  · rintro ⟨r,⟨hr0,hr1⟩,_,⟨v,hv,rfl⟩,rfl⟩
    have he : radius (R (r • v.val)) = r := by
      rw [hr,norm_smul,Real.norm_eq_abs,abs_of_pos hr0,
        show ‖v.val‖ = 1 by simp,mul_one]
    have hn : R (r • v.val) ≠ 0 := by
      intro e
      rw [e] at he
      simp [radius,ip] at he
      linarith
    refine ⟨?_,by change 0 < radius _ ∧ radius _ < 1; rw [he]; exact ⟨hr0,hr1⟩⟩
    rw [seed,if_neg hn,he,map_smul,inv_smul_smul₀ hr0.ne']
    exact hv
  · rintro ⟨hx,ha⟩
    change 0 < radius (R x) ∧ radius (R x) < 1 at ha
    rw [hr] at ha
    let v : Sph E := ⟨‖x‖⁻¹ • x,by simp [norm_smul, (norm_pos_iff.mp ha.1)]⟩
    refine ⟨‖x‖,ha,v.val,⟨v,?_,rfl⟩,smul_inv_smul₀ ha.1.ne' x⟩
    rw [seed,if_neg (show R x ≠ 0 from (map_ne_zero_iff R R.injective).mpr
      (norm_pos_iff.mp ha.1)),hr,← map_smul] at hx
    exact hx

```

</details>

The event `AllSeen` records the nonzero raw coordinate and all visits. It survives seeding. The nonzero coordinate remains nonzero after positive rescaling and the solution from the twice-seeded input is the same chosen solution since the initialized inputs coincide.

<details>
<summary>Lean 4 · The measurable event survives normalization · SymmetricConjecture2.lean 2776–2804</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2776-L2804)

```lean
def AllSeen (N : Net ι) (u : Config ι n) :=
  (u 0).1 ≠ 0 ∧ ∀ i, Visit N (solution N) u i
theorem seen_meas (N : Net ι) (n : ℕ) :
    MeasurableSet {u : Config ι n | AllSeen N u} := by
  unfold AllSeen
  rw [setOf_and,setOf_forall]
  exact (measurableSet_eq_fun (measurable_pi_apply (0:Fin (n+1))).fst measurable_const).compl.inter
    (MeasurableSet.iInter fun i => (solve N n).visit i)

def normalize (u : Config ι n) := fun i => seed (u i)
theorem seen_norm {u : Config ι n} (h : AllSeen N u) : AllSeen N (normalize u) := by
  have e : solution N (normalize u) = solution N u := by
    have h' : (fun i => seed (normalize u i)) = (fun i => seed (u i)) :=
      funext fun _ => (seed_unit _).seed_eq
    unfold solution
    congr 1
    rw [h']
  constructor
  · obtain ⟨r,hr⟩ := seed_ray (u 0)
    intro he
    apply h.1
    have H := congrArg Prod.fst hr
    change (seed (u 0)).1 = 0 at he
    simpa [he] using H.symm
  · intro i
    unfold Visit
    rw [e]
    exact h.2 i

```

</details>

## Transferring the event one measure at a time

**Sources** · [Comparison of Haar measures](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/Haar/Unique.lean#L917) · [Restriction of a product](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Constructions/Pi.lean#L406) · [Coordinate pushforwards](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Constructions/Pi.lean#L375) · [Equality on rectangles](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Constructions/Pi.lean#L275)

Write $\nu^{\otimes N}$ for the product of $N$ copies of $\nu$, and similarly for the other measures. A measure $\alpha$ is **absolutely continuous with respect to** $\beta$ when $\beta(B)=0$ implies $\alpha(B)=0$. This is exactly the direction needed to transfer a probability-one statement. On a space of infinite measure we instead say that the failure set has measure zero.

The measure $\nu$ is again an additive Haar volume. Its finite product has the same null sets as the raw law. Restrict each token to $D$, which has finite volume, and push each forward by `seed`. Then `AllSeen` still holds almost everywhere. For a rectangle of conditions $B_1,\ldots,B_N$, writing $\tau=\operatorname{seed}_*(\nu|_D)$, the product of the one-token identities gives

$$
 \prod_{i=1}^N(R_*\sigma)(B_i)
 =\prod_{i=1}^N[d\,\tau(B_i)]
 =d^N\prod_{i=1}^N\tau(B_i).
$$

Products here mean multiplication over the indices. These product measures have finite total mass and are determined by measurable rectangles. The positive finite factor $d^N$ leaves null sets unchanged. We have proved the event for the coordinates of almost every original list of unit vectors.

Here are the changes in the exceptional set, in the order used in Lean. Let $B$ be the complement of `AllSeen`, let $s$ apply `seed` to each row and put $\gamma=\nu|_D$. The domain $D$ is bounded, so $\gamma$ is finite. We have $\operatorname{Law}(B)=0$ and $s^{-1}(B)\subseteq B$ since success survives seeding. The product $\nu^{\otimes N}$ is another Haar volume in the full coordinate space. Absolute continuity gives

$$
 \nu^{\otimes N}(s^{-1}(B))\le\nu^{\otimes N}(B)=0.
$$

Restricting to $D$ in each position and pushing forward gives

$$
\begin{aligned}
 \gamma^{\otimes N}(s^{-1}(B))
 &=\nu^{\otimes N}(D^N\cap s^{-1}(B))=0,\\
 \tau^{\otimes N}(B)
 &=(s_*\gamma^{\otimes N})(B)
   =\gamma^{\otimes N}(s^{-1}(B))=0,\\
 (R_*\sigma)^{\otimes N}(B)&=d^N\tau^{\otimes N}(B)=d^N\cdot0=0 .
\end{aligned}
$$

Here $D^N$ is the set of lists whose every entry is in $D$. The equality for $\tau$ follows by taking preimages of rectangular restrictions in each coordinate and multiplying. Finally $(R_*\sigma)^{\otimes N}(B)$ is precisely the product surface measure of all original lists whose coordinate images fail. This last preimage step returns the statement to the original spheres.

<details>
<summary>Lean 4 · Passing to the product of surface measures · SymmetricConjecture2.lean 2805–2854</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2805-L2854)

```lean
theorem surface_visits (μ : Measure E) [μ.IsAddHaarMeasure] (R : E ≃L[ℝ] Pt ι)
    (hr : ∀ x, radius (R x) = ‖x‖) (N : Net ι) (n : ℕ) :
    ∀ᵐ u ∂Measure.pi (fun _ : Fin (n+1) => μ.toSphere), AllSeen N (coords R u) := by
  let ν := μ.map R
  let ξ := ν.restrict (ann ι)
  let d := (Module.finrank ℝ E : ℝ≥0∞)
  haveI : ν.IsAddHaarMeasure := R.isAddHaarMeasure_map μ
  haveI : IsFiniteMeasure ξ := by
    have b : Bornology.IsBounded (ann ι) := by
      apply Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := (0:Pt ι)) (r := 1))
      intro z hz
      have hh : z = radius z • seed z := by
        have hn : z ≠ 0 := by intro e; have h0 := hz.1; simp [e,radius,ip] at h0
        rw [seed,if_neg hn,smul_inv_smul₀ hz.1.ne']
      rw [Metric.mem_closedBall,dist_zero_right]
      calc
        _ = ‖radius z • seed z‖ := congrArg norm hh
        _ ≤ 1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz.1]
                    exact mul_le_one₀ hz.2.le (norm_nonneg _) (seed_unit z).norm
    exact ⟨by simpa [ξ] using b.measure_lt_top (μ := ν)⟩
  haveI : (Law ι n).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure (fun _ => Leb ι)
  have hraw : ∀ᵐ u ∂Measure.pi (fun _ : Fin (n+1) => ξ), AllSeen N (normalize u) := by
    have h := (Measure.absolutelyContinuous_isAddHaarMeasure
      (Measure.pi fun _ : Fin (n+1) => ν) (Law ι n)).ae_le
      ((solve N n).allVisits : ∀ᵐ u ∂Law ι n, AllSeen N u)
    unfold ξ
    rw [← Measure.restrict_pi_pi]
    exact ae_restrict_of_ae (Eventually.mono h fun _ hu => seen_norm hu)
  have hmap : ∀ᵐ u ∂Measure.pi (fun _ : Fin (n+1) => ξ.map seed), AllSeen N u := by
    have h1 := (ae_map_iff (μ := Measure.pi fun _ : Fin (n+1) => ξ)
      (f := normalize) (measurable_pi_lambda _ (fun i => seed_meas.comp
        (measurable_pi_apply i))).aemeasurable (seen_meas N n)).mpr hraw
    unfold normalize at h1
    rwa [Measure.pi_map_pi (f := fun _ => seed) (fun _ => seed_meas.aemeasurable)] at h1
  have hd : Measurable (dir R) := R.continuous.measurable.comp measurable_subtype_coe
  have H : Measure.pi (fun _ : Fin (n+1) => μ.toSphere.map (dir R)) =
      d^(n+1) • Measure.pi (fun _ : Fin (n+1) => ξ.map seed) := by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
    simp only [angular μ R hr,Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
    simp [d,ξ,ν]
  apply (ae_map_iff (f := coords R)
    (measurable_pi_lambda _ (fun i => hd.comp (measurable_pi_apply i))).aemeasurable (seen_meas N n)).mp
  unfold coords
  rw [Measure.pi_map_pi (f := fun _ => dir R) (fun _ => hd.aemeasurable),H]
  exact Measure.ae_smul_measure hmap _
end CSA
end

```

</details>

## Finishing the theorem

**Sources** · [Theorem Proving in Lean 4, axioms](https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/) · [Lean 4.24 kernel replay](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Replay.lean) · [verified axiom lists](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/verification.txt)

A unit input already equals its seed. Decoding the chosen coordinate solution by $R^{-1}$ gives a solution at every starting list, and encoding any two such solutions proves uniqueness by the distance estimate. For starts satisfying `AllSeen`, goodness after reflection gives $MRx_i(t)\to e$. Applying $M$ again, and then $R^{-1}$, gives

$$
\begin{aligned}
 x_i(t)&\longrightarrow R^{-1}Me
 = R^{-1}\left(\frac{\operatorname{lead}(Rx_1(0))}
                      {\|\operatorname{lead}(Rx_1(0))\|}\right)\\
 &=\frac{R^{-1}R(Px_1(0))}{\|R(Px_1(0))\|}
 =\frac{Px_1(0)}{\|Px_1(0)\|}.
\end{aligned}
$$

The nonzero projection justified the division. Uniqueness transfers that limit to every solution with the given start.

Why may we use the particular path constructed by Lean for a statement about every path? For any supplied solution $x$ with the same initial directions, `encode` gives a coordinate solution $Y$ with the same start as the chosen $X$. For each $t\ge0$, $\|Y(t)-X(t)\|\le e^{Kt}\|Y(0)-X(0)\|=e^{Kt}\cdot0=0$. Hence $Y(t)=X(t)$ for all such $t$. Two functions that agree on a whole tail have identical limit tests. Applying the continuous linear maps $M$ and $R^{-1}$ preserves the limit, giving exactly the formula above.

<details>
<summary>Lean 4 · Decoding existence, uniqueness and the limit · SymmetricConjecture2.lean 3043–3090</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L3043-L3090)

```lean
omit [FiniteDimensional ℝ E] in
theorem Represents.start (a : Represents N V β Q K R) (u : Fin (n+1) → Sph E) :
    solution N (coords R u) 0 = coords R u := by
  funext i
  rw [(solve N n).init]
  exact ((a.unit _).mpr (by simp)).seed_eq

omit [FiniteDimensional ℝ E] in
theorem Represents.exists_flow (a : Represents N V β Q K R) (u : Fin (n+1) → Sph E) :
    ∃ x, CSAFlow β Q K V u x :=
  ⟨_,a.decode ((solve N n).ode _) (a.start u)⟩

omit [FiniteDimensional ℝ E] in
theorem Represents.unique (a : Represents N V β Q K R) {x y : ℝ → Fin (n+1) → E}
    (hx : CSAFlow β Q K V u x) (hy : CSAFlow β Q K V u y) :
    ∀ t ≥ 0, x t = y t := by
  intro t ht
  have H := system_unique (a.encode hx) (a.encode hy) (by funext i; rw [hx.init,hy.init]) t ht
  exact funext fun i => R.injective (congrFun H i)

def proj (V : E →ₗ[ℝ] E) (l : ℝ) (x : E) := (Module.End.eigenspace V l).starProjection x
def normalized (x : E) := ‖x‖⁻¹ • x

theorem Represents.consensus (a : Represents N V β Q K R) (hu : AllSeen N (coords R u)) :
    CSA.proj V N.lam (u 0).val ≠ 0 ∧
    ∀ x, CSAFlow β Q K V u x → ∀ i, Tendsto (fun t => x t i) atTop
      (𝓝 (normalized (CSA.proj V N.lam (u 0).val))) := by
  let z := coords R u
  let W := solution N z
  have h0 : W 0 = z := a.start u
  have hle : lead N (W 0 0) ≠ 0 := (solve N n).leads hu.1
  have he : R (CSA.proj V N.lam (u 0).val) = lead N (W 0 0) := by
    rw [h0]; exact a.proj _
  refine ⟨fun h => hle (by rw [← he,h,map_zero]),fun x hx i => ?_⟩
  have g := fromSeen ((solve N n).ode z) hle i (fun j _ => hu.2 j)
  let w := axis N (W 0 0)
  have lim : Tendsto (fun t => W t i) atTop (𝓝 (target N (W 0 0))) := by
    simpa only [Function.comp_def,rotPath,w,W,mirror_twice,reflect_pole N _ hle]
      using ((mirror w).continuous.tendsto pole).comp g.lim
  have hlim := (R.symm.continuous.tendsto _).comp lim
  rw [target,← he,a.rad,map_smul,R.symm_apply_apply] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact congrFun (a.unique (a.decode ((solve N n).ode z) h0) hx t ht) i

end CSA
end

```

</details>

In the final declaration `hm` forces ambient dimension at least two. Write it as $k+1$ to separate one coordinate. `repeated` gives another coordinate at the proposed largest eigenvalue. The two inequalities from ordering and `hmax` identify the first eigenvalue with it. The lines constructing `N`, `R` and `a` choose the eigenbasis model and its representation proof. The first component of `refine` gives existence and uniqueness for every input. `filter_upwards` takes an input satisfying the surface visit event. The equality `he` identifies the eigenvalue, and `a.consensus` yields the remaining conclusion.

<details>
<summary>Lean 4 · The complete statement and final proof of Theorem 1 · SymmetricConjecture2.lean 3129–3166</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L3129-L3166)

```lean
/-- Symmetric case of Conjecture 2 of Karagodin, Polyanskiy and Rigollet.
`n+1` is the number of tokens. The model includes self-attention.
`proj V l` is orthogonal projection **onto** the top eigenspace and
`normalized` divides by its Euclidean norm. -/
theorem symmetric_conjecture_two
    (hV : V.IsSymmetric) (hp : 0 < l)
    (hmax : ∀ r : ℝ, Module.End.HasEigenvalue V r → r ≤ l)
    (hm : 2 ≤ Module.finrank ℝ (Module.End.eigenspace V l))
    (β : ℝ) (Q K : E →ₗ[ℝ] E) (n : ℕ) (μ : Measure E) [μ.IsAddHaarMeasure] :
    (∀ u : Fin (n+1) → Sph E, (∃ x, CSAFlow β Q K V u x) ∧
      ∀ x y, CSAFlow β Q K V u x → CSAFlow β Q K V u y → ∀ t ≥ 0, x t = y t) ∧
    ∀ᵐ u ∂Measure.pi (fun _ : Fin (n+1) => μ.toSphere),
      proj V l (u 0).val ≠ 0 ∧
      ∀ x, CSAFlow β Q K V u x → ∀ i,
        Tendsto (fun t => x t i) atTop (𝓝 (normalized (proj V l (u 0).val))) := by
  have hd0 := hm.trans (Submodule.finrank_le _)
  obtain ⟨k,hk⟩ : ∃ k, Module.finrank ℝ E = k+1 := ⟨Module.finrank ℝ E - 1, by omega⟩
  obtain ⟨j,hj⟩ := repeated hV hk hm
  have he : hV.eigenvalues hk 0 = l := by
    apply le_antisymm
    · exact hmax _ (hV.hasEigenvalue_eigenvalues hk 0)
    · exact hj.ge.trans (hV.eigenvalues_antitone hk (Fin.zero_le _))
  have p : 0 < hV.eigenvalues hk 0 := hp.trans_eq he.symm
  have t : ∃ j : Fin k, hV.eigenvalues hk j.succ = hV.eigenvalues hk 0 :=
    ⟨j,hj.trans he.symm⟩
  let N := eigenNet hV hk p t β Q K
  let R := basis hV hk
  have a : Represents N V β Q K R := basis_rep hV hk p t β Q K
  refine ⟨fun u => ⟨a.exists_flow u,fun _ _ => a.unique⟩,?_⟩
  filter_upwards [surface_visits μ R a.rad N n] with u hu
  rw [← he]
  exact a.consensus hu

end CSA
end

#check CSA.symmetric_conjecture_two
#print axioms CSA.symmetric_conjecture_two
```

</details>

The final two commands display the theorem and report which foundational assumptions it uses. The project additionally checks the compiled declarations in a fresh Lean process. The three reported assumptions are propositional extensionality (logically equivalent propositions are equal), classical choice (choose a witness when one exists) and quotient soundness (equivalent representatives give the same equivalence class). These checks concern the formal expressions. Deciding whether those expressions describe the intended model is a separate task, addressed next.

---

[All chapters](README.md) · [Previous](05-volume.md) · [Next](07-deepmind.md) · [Printable guide](consensus-guide.pdf)
