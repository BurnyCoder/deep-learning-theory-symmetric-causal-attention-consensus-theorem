[All chapters](README.md) · [Previous](03-rows.md) · [Next](05-volume.md) · [Printable guide](consensus-guide.pdf)

# Why a token on the opposite side has a limit

Suppose the earlier rows are good and $u\le-a_0<0$ eventually. We will prove that the current slope $v$ tends to an equilibrium of the equation obtained by replacing every earlier row by its limit $e$. We call that substitution **freezing the prefix**. We must account for the difference between the moving and frozen equations.

## Grouping coordinates that have the same rate

**Sources** · [Yi, §6, for the scalar-complement case](https://arxiv.org/abs/2611.39030) · [Mathematics in Lean, filters](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html)

Use the quotient equation $v_i'=c_i v_i+g_i$. In this chapter $i$ indexes a coordinate, not a row. Write $y$ for the prefix, $p$ for the frozen prefix, $C_i(y,v)$ for the value of $c_i$ at that pair. Each $v_i$ is bounded by $1/a_0$, each $c_i$ is bounded, and $g_i$ is fast. Because the $H/(-u)$ terms cancel,

$$
 c_i-c_j=(\mu_i-\lambda)q-(\mu_j-\lambda)q=(\mu_i-\mu_j)q .
$$

Equal eigenvalues give identical coefficients. If $\mu_i<\mu_j$, then $c_i-c_j\le-(\mu_j-\mu_i)q_0<0$. These inequalities remain valid even if $q$ varies in time.

For a finite set of coordinates $I$ define its **energy** $E_I=\sum_{i\in I}v_i^2$. This is a measure of squared size. It need not be conserved. It is nonnegative, bounded and has derivative

$$
 E_I'=\sum_{i\in I}2v_iv_i'
     =\sum_{i\in I}2v_i(c_i v_i+g_i)
     =\sum_{i\in I}(2c_i v_i^2+2v_i g_i).
$$

For bounded $f,g$, the inequalities $|fg|\le C_f C_g$ and $|f+g|\le C_f+C_g$ follow from bounds $C_f,C_g$ on their absolute values. For bounded $f$ and $g\to0$, $|fg|\le C_f|g|\to0$. These estimates justify the finite sums below.

<details>
<summary>Lean 4 · Bounded sums, products and vanishing factors · SymmetricConjecture2.lean 481–523</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L481-L523)

```lean
/-! ## 3. Energy derivatives and normalized coordinates -/

noncomputable section
open Filter Topology Set Real
namespace CSA
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι]

theorem Bdd.mul {f g : ℝ → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun t => f t*g t) := by
  obtain ⟨C,h⟩ := hf
  obtain ⟨D,k⟩ := hg
  refine ⟨C*D,?_⟩
  filter_upwards [h,k] with t u v
  rw [abs_mul]
  exact mul_le_mul u v (abs_nonneg _) ((abs_nonneg _).trans u)

theorem Bdd.add {f g : ℝ → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun t => f t+g t) := by
  obtain ⟨C,h⟩ := hf
  obtain ⟨D,k⟩ := hg
  exact ⟨C+D,(h.and k).mono fun _ h => (abs_add_le _ _).trans (add_le_add h.1 h.2)⟩

theorem bconst (a : ℝ) : Bdd (fun _ => a) := ⟨|a|, Eventually.of_forall fun _ => le_rfl⟩

omit [Fintype ι] in
theorem bsum (s : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Bdd (f i)) :
    Bdd (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bconst 0
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem van_mul {f g : ℝ → ℝ} (h : Bdd f) (v : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t => f t*g t) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have z : Tendsto (fun t => C*|g t|) atTop (𝓝 0) := by simpa using v.abs.const_mul C
  refine tendsto_const_nhds.squeeze' z (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hC] with t ht
  simp only [Function.comp_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

```

</details>

<details>
<summary>Lean 4 · Definition of energy · SymmetricConjecture2.lean 534–535</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L534-L535)

```lean
def energy (s : Finset ι) (x : ℝ → ι → ℝ) (t : ℝ) := ∑ i ∈ s, (x t i)^2

```

</details>

<details>
<summary>Lean 4 · Differentiating the sum of squares · SymmetricConjecture2.lean 579–599</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L579-L599)

```lean
omit [Fintype ι] in
theorem energy_nonneg (s : Finset ι) (x : ℝ → ι → ℝ) (t : ℝ) : 0 ≤ energy s x t :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype ι] in
theorem energy_bdd (s : Finset ι) {x : ℝ → ι → ℝ}
    (h : ∀ i, Bdd (fun t => x t i)) : Bdd (energy s x) := by
  unfold energy
  simp only [sq]
  exact bsum s (fun i t => x t i * x t i) (fun i => (h i).mul (h i))

theorem energy_deriv (s : Finset ι) {x c g : ℝ → ι → ℝ}
    (h : ∀ i, Tail (fun t => HasDerivAt (fun s => x s i) (c t i*x t i + g t i) t)) :
    Tail (fun t => HasDerivAt (energy s x)
      (∑ i ∈ s, (2*c t i*(x t i)^2 + 2*x t i*g t i)) t) := by
  filter_upwards [eventually_all.mpr h] with t ht
  apply HasDerivAt.fun_sum
  intro i _
  convert (ht i).pow 2 using 1
  simp; ring

```

</details>

Let $F=\sum_i v_i^2$. The phrase `AtZero F b a` means that, given any desired error, once time is large enough **and** $F$ is small enough, $b$ differs from $a$ by less than that error. It does not assert $F\to0$. Since $|v_i|\le\sqrt F$, the conditions force $v$ close to zero. Since $y\to p$ and $C_i$ is continuous, $2C_i(y,v)$ is then close to $2C_i(p,0)$. Lean writes the simultaneous restrictions with the intersection symbol `⊓` on filters and `comap`, which imposes a condition on an input through its output.

<details>
<summary>Lean 4 · Conditional approach to zero and late positive visits · SymmetricConjecture2.lean 360–382</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L360-L382)

```lean
/-! ## 2. Lower barriers for persistent energy -/

noncomputable section
open Filter Topology Set Real
namespace CSA
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Convergence along approaches to the origin. -/
def AtZero (F b : ℝ → ℝ) (b₀ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ > 0, Tail (fun t => F t ≤ δ → |b t - b₀| < ε)

theorem tail_freq {P : ℝ → ℝ} (hn : Tail (fun t => 0 ≤ P t))
    (hf : ¬Tendsto P atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ Often (fun t => c < P t) := by
  by_contra! h
  apply hf
  refine tendsto_order.2 ⟨fun a ha => hn.mono fun _ hx => ha.trans_le hx, fun b hb => ?_⟩
  have H := h _ (half_pos hb)
  by_contra hh
  exact H ((show Often (fun t => ¬P t < b) from fun he =>
    hh (he.mono fun x h => not_not.mp h)).mono fun _ ht => (half_lt_self hb).trans_le (le_of_not_gt ht))

```

</details>

<details>
<summary>Lean 4 · Continuity at the frozen origin · SymmetricConjecture2.lean 816–860</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L816-L860)

```lean
/-! ## 5. Freezing the prefix and using the real analytic identity theorem -/

noncomputable section
open Filter Topology Set Real
namespace CSA
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped ContDiff
variable {ι : Type} [Fintype ι] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ Y] in
theorem localOrigin {v : ℝ → ι → ℝ} {y : ℝ → Y} {p : Y} (hy : Tendsto y atTop (𝓝 p))
    {C : Y × (ι → ℝ) → ℝ} (hc : Continuous C) :
    AtZero (energy Finset.univ v) (fun t => 2 * C (y t, v t)) (2 * C (p,0)) := by
  let F := energy Finset.univ v
  let l := atTop ⊓ comap F (𝓝 0)
  have he : Tendsto F l (𝓝 0) := tendsto_comap.mono_left inf_le_right
  have hv : Tendsto v l (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    change Tendsto _ _ (𝓝 (0:ℝ))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun t => √(F t)) l (𝓝 0) by simpa using he.sqrt)
      (fun _ => abs_nonneg _)
    intro t
    dsimp only
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => v t i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  have hg := (hc.continuousAt.tendsto.comp
    ((hy.mono_left (show l ≤ atTop from inf_le_left)).prodMk_nhds hv)).const_mul 2
  intro ε hp
  obtain ⟨s,hs,u,hu,eq⟩ := mem_inf_iff.mp (Metric.tendsto_nhds.mp hg ε hp)
  obtain ⟨U,hU,hu'⟩ := mem_comap.mp hu
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨δ/2, half_pos hd, ?_⟩
  filter_upwards [hs] with t ht h
  rw [← Real.dist_eq]
  exact (show t ∈ _ from eq.symm ▸ (show t ∈ s ∩ u from ⟨ht,hu' (hδ
    (show F t ∈ Metric.ball 0 δ by
      rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_of_nonneg (energy_nonneg _ _ _)]
      exact h.trans_lt (half_lt_self hd)))⟩))

```

</details>

<details>
<summary>Lean 4 · The hypotheses of Diagonal and the equal-eigenvalue group · SymmetricConjecture2.lean 621–644</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L621-L644)

```lean
/-! ## 4. Selection of a dominant spectral group and convergence along a ray -/

noncomputable section
open Filter Topology Set Real
namespace CSA
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι]

structure Diagonal (x c g : ℝ → ι → ℝ) (μ : ι → ℝ) : Prop where
  bounded : ∀ i, Bdd (fun t => x t i)
  coeff : ∀ i, Bdd (fun t => c t i)
  origin : ∀ i, ∃ a, AtZero (energy Finset.univ x) (fun t => 2*c t i) a
  error : ∀ i, Fast (fun t => g t i)
  ode : ∀ i, Tail (fun t => HasDerivAt (fun s => x s i) (c t i * x t i + g t i) t)
  same : ∀ i j, μ i = μ j → ∀ t, c t i = c t j
  gap : ∀ i j, μ i < μ j → ∃ d > 0, Tail (fun t => c t i - c t j ≤ -d)

variable {x c g : ℝ → ι → ℝ} {μ : ι → ℝ}

def mass (μ : ι → ℝ) (j : ι) (x : ℝ → ι → ℝ) :=
  energy (Finset.univ.filter (fun i => μ i = μ j)) x

```

</details>

If all $v_i\to0$, the limit is already known. Otherwise choose a $j$ with $v_j$ failing to tend to zero and with the largest $\mu_j$ among such coordinates. This is possible because the index set is finite. Define

$$
 I=\{i:\mu_i=\mu_j\},\quad P=\sum_{i\in I}v_i^2,\quad
 b=2c_j,\quad G=\sum_{i\in I}2v_i g_i .
$$

The symbol $P$ here means a number depending on time. Projection returns in the later chapters. Since $c_i=c_j$ on $I$, $P'=2c_jP+G=bP+G$, with $G$ fast. Also $0\le P\le F$, and $P$ cannot tend to zero since $|v_j|\le\sqrt P$. Hence some $m>0$ has $P>m$ arbitrarily late. Indeed, if every $m>0$ eventually bounded $P$ above, $P$ would tend to zero.

For $F$, add and subtract $2c_j v_i^2$ in each term. Terms $2(c_i-c_j)v_i^2$ with $\mu_i\le\mu_j$ are nonpositive. For larger $\mu_i$ they tend to zero because $v_i\to0$ by choice of $j$. Therefore

$$
\begin{aligned}
 F'&=bF+\sum_i2(c_i-c_j)v_i^2+\sum_i2v_i g_i\\
 &\le bF+E,\qquad
 E=\sum_{\mu_i>\mu_j}2(c_i-c_j)v_i^2+\sum_i2v_i g_i\longrightarrow0.
\end{aligned}
$$

The error $E$ need only tend to zero. The stronger fast bound is needed on $G$.

<details>
<summary>Lean 4 · Choosing the highest group that persists · SymmetricConjecture2.lean 645–715</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L645-L715)

```lean
theorem Diagonal.select (h : Diagonal x c g μ) (j : ι)
    (hj : ¬Tendsto (fun t => x t j) atTop (𝓝 0))
    (top : ∀ i, μ j < μ i → Tendsto (fun t => x t i) atTop (𝓝 0)) :
    ∃ G : ℝ → ℝ, Fast G ∧
      Tail (fun t => HasDerivAt (mass μ j x) (2*c t j*mass μ j x t + G t) t) ∧
      ∀ r : ℝ, 0 < r → ∃ K : ℝ, 0 < K ∧
      Tail (fun t => K * exp (-r*t) ≤ mass μ j x t) := by
  classical
  let s := Finset.univ.filter (fun i => μ i = μ j)
  let F := energy Finset.univ x
  let P := mass μ j x
  let G := fun t => ∑ i ∈ s, 2*x t i*g t i
  have gg (i : ι) : Fast (fun t => 2*x t i*g t i) :=
    (h.error i).bmul ((bconst 2).mul (h.bounded i))
  have gf : Fast G := fast_sum s (fun i t => 2*x t i*g t i) (fun i _ => gg i)
  have pd : Tail (fun t => HasDerivAt P (2*c t j*P t + G t) t) := by
    filter_upwards [energy_deriv s h.ode] with t ht
    convert ht using 1
    change 2*c t j * (∑ i ∈ s, (x t i)^2) + (∑ i ∈ s, 2*x t i*g t i) = _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h.same i j (Finset.mem_filter.mp hi).2 t]
  refine ⟨G,gf,pd,?_⟩
  let e := fun i t => (if μ j < μ i then 2*(c t i - c t j)*(x t i)^2 else 0) +
    2*x t i*g t i
  have ev : Tendsto (fun t => ∑ i, e i t) atTop (𝓝 0) := by
    have H (i : ι) : Tendsto (e i) atTop (𝓝 0) := by
      unfold e
      rw [← zero_add (0:ℝ)]
      refine Tendsto.add ?_ (gg i).zero
      split_ifs with lt
      · have hb : Bdd (fun t => 2*(c t i - c t j)) := by
          simp only [sub_eq_add_neg, ← neg_one_mul (c _ j)]
          exact (bconst 2).mul ((h.coeff i).add ((bconst (-1)).mul (h.coeff j)))
        exact van_mul hb (by simpa using (top i lt).pow 2)
      · simp
    simpa using tendsto_finset_sum (a := fun _ => (0:ℝ)) Finset.univ (fun i _ => H i)
  have up : Tail (fun t => (∑ i, (2*c t i*(x t i)^2 + 2*x t i*g t i)) ≤
      2*c t j * F t + ∑ i, e i t) := by
    have H (i : ι) : Tail (fun t => 2*c t i*(x t i)^2 + 2*x t i*g t i ≤
        2*c t j * (x t i)^2 + e i t) := by
      by_cases lt : μ j < μ i
      · exact Eventually.of_forall fun t => by dsimp [e]; rw [if_pos lt]; linarith
      have hh : Tail (fun t => c t i ≤ c t j) := by
        rcases lt_or_eq_of_le (le_of_not_gt lt) with l|l
        · obtain ⟨d,hd,hg⟩ := h.gap i j l
          exact hg.mono fun t hg => by linarith
        · exact Eventually.of_forall fun t => (h.same _ _ l t).le
      filter_upwards [hh] with t ht
      dsimp [e]; rw [if_neg lt]
      linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (x t i))]
    filter_upwards [eventually_all.mpr H] with t ht
    unfold F energy
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ht i
  have le (t : ℝ) : 0 ≤ P t ∧ P t ≤ F t := by
    refine ⟨energy_nonneg _ _ _,?_⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => sq_nonneg (x t i))
  obtain ⟨a,ha⟩ := h.origin j
  apply subexp (energy_deriv Finset.univ h.ode) pd ev up (Eventually.of_forall fun _ => rfl)
    ha ((bconst 2).mul (h.coeff j)) (energy_bdd _ h.bounded) gf (Eventually.of_forall le)
  intro hlim
  apply hj
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have z : Tendsto (fun t => √(P t)) atTop (𝓝 0) := by simpa using hlim.sqrt
  refine tendsto_const_nhds.squeeze z (fun t => abs_nonneg _) (fun t => ?_)
  rw [Function.comp_apply,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => x t i ^ 2)
    (fun i _ => sq_nonneg _) (show j ∈ s by simp [s]))

```

</details>

## Why dividing by the group length is safe

**Sources** · [the underlying barrier inequality](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Calculus/MeanValue.lean#L180)

We need $P$ to stay above a slowly falling barrier. Frequent visits above $m$ alone do not rule out very deep dips. Write $a=2C_j(p,0)$ and choose $r>0$ such that $|G|\le e^{-rt}$ eventually. Put $k=r/2$.

First find $\delta>0$ such that, sufficiently late, $F<\delta$ implies $b\ge-k/2$. For $a\ge0$, use `AtZero` with error $k/2$. For $a<0$, use error $-a/2$ instead. For some sufficiently small $d>0$, whenever $F\le d$ late enough, $b<a/2<0$. Set $c=\min(d,m)>0$. At $F=c$, once $|E|<-ac/2$, we have $F'\le bc+E<(a/2)c-ac/2=0$. A crossing upward is impossible. Since $F\ge P>m\ge c$ arbitrarily late, $F$ cannot drop below $c$ after this time. Take $\delta=c$. The implication now holds because its premise is eventually false.

<details>
<summary>Lean 4 · A negative limiting coefficient excludes repeated small energies · SymmetricConjecture2.lean 383–410</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L383-L410)

```lean
/-- If the limiting common growth rate is negative near zero, a persistent
    component forces the total energy to remain away from zero. -/
theorem stay_away {F D b e : ℝ → ℝ} {a : ℝ} (ha : a < 0)
    (hd : Tail (fun t => HasDerivAt F (D t) t))
    (he : Tendsto e atTop (𝓝 0))
    (hu : Tail (fun t => D t ≤ b t * F t + e t))
    (hc : AtZero F b a)
    (hf : ∃ c : ℝ, 0 < c ∧ Often (fun t => c < F t)) :
    ∃ c : ℝ, 0 < c ∧ Tail (fun t => c ≤ F t) := by
  obtain ⟨m,hm,hf⟩ := hf
  obtain ⟨δ,hδ,h⟩ := hc (-a/2) (by linarith)
  let c := min δ m
  have cp : 0 < c := lt_min hδ hm
  refine ⟨c,cp,?_⟩
  have dir : Tail (fun t => F t = c → D t < 0) := by
    filter_upwards [h,hu, he.eventually_lt_const (show 0 < -a/2*c by
      exact mul_pos (by linarith) cp)] with t h hu he eq
    have H := (abs_lt.mp (h (eq.trans_le (min_le_left _ _)))).2
    rw [eq] at hu
    linarith [mul_lt_mul_of_pos_right H cp]
  by_contra hl
  have freq : Often (fun t => -c < -F t) := by
    intro hn
    exact hl (hn.mono fun _ hh => neg_le_neg_iff.mp (le_of_not_gt hh))
  exact noDown (f := fun t => -F t) (d := fun t => -D t) (k := -c)
    (hd.mono fun _ h => h.neg) (dir.mono fun _ h eq => neg_pos.mpr (h (neg_inj.mp eq)))
    freq (hf.mono fun _ h => neg_lt_neg ((min_le_right δ m).trans_lt h))

```

</details>

Choose a bound $|b|\le C$, set $K=k\delta/(C+1)>0$ and use the moving barrier

$$
 B=e^{-kt}(K+F),\qquad B'=e^{-kt}[F'-k(K+F)].
$$

Since $F$ is bounded, $B\to0$. Thus $P>B$ arbitrarily late. At any late contact $P=B$ compute

$$
\begin{aligned}
 P'-B'&=bP+G-e^{-kt}[F'-k(K+F)]\\
 &\ge e^{-kt}[b(K+F)-bF-E+k(K+F)]+G\\
 &=e^{-kt}[bK+kK+kF-E]+G\\
 &\ge e^{-kt}[bK+kK+kF-|E|-e^{-(r-k)t}].
\end{aligned}
$$

For $F<\delta$, $bK+kK+kF\ge-kK/2+kK=kK/2$. For $F\ge\delta$, this sum is at least $-CK+kK+k\delta\ge kK$, since $CK=Ck\delta/(C+1)\le k\delta$. Both error terms in brackets tend to zero, so $P'>B'$ eventually at equality. The one-way crossing rule gives $P\ge B\ge Ke^{-kt}$ eventually.

<details>
<summary>Lean 4 · A lower bound that survives the moving prefix · SymmetricConjecture2.lean 411–480</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L411-L480)

```lean
/-- A lower barrier for a non-vanishing group of modes. -/
theorem group_lower {F D P Q b e g : ℝ → ℝ} {a r : ℝ}
    (hd : Tail (fun t => HasDerivAt F (D t) t))
    (hp : Tail (fun t => HasDerivAt P (Q t) t))
    (he : Tendsto e atTop (𝓝 0))
    (hu : Tail (fun t => D t ≤ b t * F t + e t))
    (hv : Tail (fun t => Q t = b t * P t + g t))
    (hc : AtZero F b a) (hb : Bdd b) (hF : Bdd F)
    (hr : 0 < r) (hg : Tail (fun t => |g t| ≤ exp (-r*t)))
    (hle : Tail (fun t => 0 ≤ P t ∧ P t ≤ F t))
    (hn : ¬Tendsto P atTop (𝓝 0)) :
    ∃ K : ℝ, 0 < K ∧ Tail (fun t => K * exp (-(r/2)*t) ≤ P t) := by
  obtain ⟨m,hm,hmP⟩ := tail_freq (hle.mono fun _ h => h.1) hn
  let k := r/2
  have hk : 0 < k := half_pos hr
  have ex : ∃ δ > 0, Tail (fun t => F t < δ → -k/2 ≤ b t) := by
    by_cases h : a < 0
    · obtain ⟨c,cp,hc'⟩ := stay_away h hd he hu hc
        ⟨m,hm,(hmP.and_eventually hle).mono fun _ h' => h'.1.trans_le h'.2.2⟩
      exact ⟨c,cp,hc'.mono fun _ h' e => False.elim (e.not_ge h')⟩
    · obtain ⟨δ,hδ,hc'⟩ := hc (k/2) (by positivity)
      exact ⟨δ,hδ,hc'.mono fun _ h' e => by linarith [(abs_lt.mp (h' e.le)).1]⟩
  obtain ⟨δ,hδ,hδb⟩ := ex
  obtain ⟨C,hC⟩ := hb
  obtain ⟨M,hM⟩ := hF
  have C0 : 0 ≤ C := by obtain ⟨t,ht⟩ := hC.exists; exact (abs_nonneg _).trans ht
  let K := k*δ/(C+1)
  have kp : 0 < K := by unfold K; positivity
  have kc : C*K ≤ k*δ := by
    have H : K * (C+1) = k*δ := div_mul_cancel₀ _ (by positivity)
    linarith
  let B := fun t => exp (-k*t)*(K+F t)
  let B' := fun t => exp (-k*t)*(D t - k*(K + F t))
  have db : Tail (fun t => HasDerivAt B (B' t) t) := by
    filter_upwards [hd] with t h
    convert (((hasDerivAt_id' t).const_mul (-k)).exp.mul (h.const_add K)) using 1
    dsimp [B']; ring
  have often : Often (fun t => B t < P t) := by
    have small : Tail (fun t => exp (-k*t)*(K+M) < m) := by
      simpa using ((dexp hk).mul_const (K+M)).eventually_lt_const (by simpa using hm : 0*(K+M)<m)
    exact (hmP.and_eventually (small.and hM)).mono fun t h =>
      lt_trans (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (add_le_add_left ((abs_le.mp h.2.2).2) K) (exp_pos _).le) h.2.1) h.1
  have gap : Tail (fun t => P t = B t → B' t < Q t) := by
    have ep : 0 < k*K/5 := by positivity
    filter_upwards [hu,hv,hg,hC,hδb,hle,he.eventually_lt_const ep,
        (dexp hk).eventually_lt_const ep] with t hu hv hg hC hδb hle he hs eq
    have base : k*K/2 ≤ b t*K+k*(K+F t) := by
      by_cases ht : F t < δ
      · nlinarith [mul_le_mul_of_nonneg_right (hδb ht) kp.le,
          mul_nonneg hk.le (hle.1.trans hle.2)]
      · have hb' := mul_le_mul_of_nonneg_right (abs_le.mp hC).1 kp.le
        have hδ' := mul_le_mul_of_nonneg_left (le_of_not_gt ht) hk.le
        linarith
    have gr : -(exp (-k*t)* (k*K/5)) ≤ g t := by
      rw [show -r*t = -k*t + -k*t by unfold k; ring, exp_add] at hg
      exact (neg_le_neg (mul_le_mul_of_nonneg_left hs.le (exp_pos _).le)).trans (abs_le.mp hg).1
    rw [hv,eq]
    dsimp [B,B']
    have A : D t - k*(K+F t) < b t*(K+F t) - k*K/5 := by linarith
    linarith [mul_lt_mul_of_pos_left A (exp_pos (-k*t))]
  refine ⟨K,kp,?_⟩
  filter_upwards [barrier hp db gap often,hle] with t ht ht'
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := K)
    (ht'.1.trans ht'.2)) (exp_pos (-k*t)).le).trans ht

end CSA
end

```

</details>

For any desired $s>0$ repeat with $r$ reduced to $\min(r,s)$. Then $k\le s$ and $Ke^{-kt}\ge Ke^{-st}$ at positive times. The constant and starting time may depend on $s$. For any fast $f$ with $|f|\le e^{-\rho t}$ take $s=\rho/2$. Now

$$
 e^{-\rho t/2}\le K\quad\text{eventually},\qquad
 P\ge K e^{-\rho t/2}\ge e^{-\rho t/2}e^{-\rho t/2}
 =(e^{-\rho t/2})^2.
$$

Both sides are nonnegative, so $\sqrt P\ge e^{-\rho t/2}>0$. Divide to obtain

$$
 \frac{|f|}{\sqrt P}\le\frac{e^{-\rho t}}{e^{-\rho t/2}}
 = e^{-\rho t+\rho t/2}=e^{-\rho t/2}.
$$

Thus division by $\sqrt P$ preserves fast decay. Repeat as often as needed. This is the reason we can take a ratio even when we have not yet proved that $P$ has a positive limit.

<details>
<summary>Lean 4 · Lower bounds at every positive rate · SymmetricConjecture2.lean 536–556</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L536-L556)

```lean
theorem subexp {P Q F D b g e : ℝ → ℝ} {a : ℝ}
    (hd : Tail (fun t => HasDerivAt F (D t) t))
    (hp : Tail (fun t => HasDerivAt P (Q t) t))
    (he : Tendsto e atTop (𝓝 0))
    (hu : Tail (fun t => D t ≤ b t * F t + e t))
    (hv : Tail (fun t => Q t = b t * P t + g t))
    (hc : AtZero F b a) (hb : Bdd b) (hF : Bdd F)
    (hg : Fast g) (hle : Tail (fun t => 0 ≤ P t ∧ P t ≤ F t))
    (hn : ¬Tendsto P atTop (𝓝 0)) :
    ∀ r : ℝ, 0 < r → ∃ K : ℝ, 0 < K ∧ Tail (fun t => K * exp (-r*t) ≤ P t) := by
  intro r hr
  obtain ⟨a',ha',hg⟩ := hg
  have hh : Tail (fun t => |g t| ≤ exp (-min a' r * t)) := by
    filter_upwards [hg,eventually_ge_atTop (0:ℝ)] with t h ht
    exact h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) ht))
  obtain ⟨K,hK,hP⟩ := group_lower hd hp he hu hv hc hb hF (lt_min ha' hr) hh hle hn
  refine ⟨K,hK,?_⟩
  filter_upwards [hP,eventually_ge_atTop (0:ℝ)] with t h ht
  exact le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith [min_le_right a' r]) ht)) hK.le) h

```

</details>

<details>
<summary>Lean 4 · Dividing fast errors by the group length · SymmetricConjecture2.lean 524–533</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L524-L533)

```lean
theorem lower_scale {P : ℝ → ℝ} (h : ∀ r : ℝ, 0 < r → ∃ K : ℝ, 0 < K ∧
    Tail (fun t => K * exp (-r*t) ≤ P t)) {f : ℝ → ℝ} (hf : Fast f) :
    Fast (fun t => f t / √(P t)) := by
  obtain ⟨a,ha,hh⟩ := hf
  obtain ⟨K,hK,hP⟩ := h (a/2) (half_pos ha)
  apply fast_scale ha hh (half_lt_self ha)
  filter_upwards [hP,(dexp (half_pos ha)).eventually_le_const hK] with t ht hs
  have H := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans ht)
  simpa [← sq,Real.sqrt_sq (exp_pos _).le] using H

```

</details>

## First the direction

**Sources** · [OpenStax, product and quotient rules](https://openstax.org/books/calculus-volume-1/pages/3-3-differentiation-rules)

Set $R=\sqrt P$ on the late interval where $P>0$. Differentiating $R^2=P$ gives $2RR'=2c_j R^2+G$, hence $R'=c_jR+G/(2R)$. For $\mu_i\le\mu_j$ take $w_i(t)=v_i/R$. Then

$$
\begin{aligned}
 w_i'&=(v_i'R-v_iR')/R^2\\
 &=\big[(c_i v_i+g_i)R-v_i(c_jR+G/(2R))\big]/R^2\\
 &=(c_i-c_j)w_i+g_i/R-v_i G/(2R^3).
\end{aligned}
$$

The last two terms are fast by one division and three divisions, respectively, and boundedness of $v_i$. If $\mu_i<\mu_j$, damping gives $w_i\to0$. If $\mu_i=\mu_j$, the derivative itself is fast, so $w_i$ has a limit $w_i^*$. Put $w_i^*=0$ for all other indices. For the smaller and equal eigenvalues, $v_i-Rw_i^*=R(w_i-w_i^*)\to0$ by boundedness of $R$. For larger eigenvalues we already had $v_i\to0$ and never divided those coordinates by $R$.

<details>
<summary>Lean 4 · Differentiating each ratio · SymmetricConjecture2.lean 557–578</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L557-L578)

```lean
/-- All the ratios with a common modal norm obey linear equations. -/
theorem ratio_eq {P Q g f a b e : ℝ → ℝ}
    (hp : Tail (fun t => HasDerivAt P (Q t) t))
    (hv : Tail (fun t => Q t = 2*b t * P t + g t))
    (hl : ∀ r : ℝ, 0 < r → ∃ K : ℝ, 0 < K ∧ Tail (fun t => K * exp (-r*t) ≤ P t))
    (hg : Fast g) (he : Fast e) (hf : Bdd f)
    (hd : Tail (fun t => HasDerivAt f (a t*f t + e t) t)) :
    ∃ err, Fast err ∧ Tail (fun t => HasDerivAt (fun s => f s / √(P s))
      ((a t - b t)*(f t / √(P t)) + err t) t) := by
  let err := fun t => e t / √(P t) + (-1/2*f t) * (g t / √(P t) / √(P t) / √(P t))
  refine ⟨err,(lower_scale hl he).add ((lower_scale hl (lower_scale hl (lower_scale hl hg))).bmul
      ((bconst (-1/2)).mul hf)),?_⟩
  obtain ⟨K,hK,hP⟩ := hl 1 one_pos
  filter_upwards [hp,hv,hP,hd] with t hp hv hP hd
  have p : 0 < P t := lt_of_lt_of_le (mul_pos hK (exp_pos _)) hP
  have ps := Real.sqrt_pos.mpr p
  convert hd.fun_div (hp.sqrt p.ne') ps.ne' using 1
  dsimp [err]
  rw [hv]
  field_simp
  nlinarith only [congrArg (fun u => b t * f t * u) (Real.sq_sqrt p.le)]

```

</details>

Write $w$ for the fixed vector of $w_i^*$. It is nonzero, since otherwise $v_j\to0$. Equivalently $\sum_{i\in I}w_i(t)^2=P/R^2=1$ gives $\sum_{i\in I}(w_i^*)^2=1$. The points $Rw$ with $R\ge0$ form a **ray**. We have proved $v(t)-R(t)w\to0$. A point can move back and forth along one ray indefinitely. We still need the length to converge.

<details>
<summary>Lean 4 · Obtaining the common ray · SymmetricConjecture2.lean 716–776</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L716-L776)

```lean
def Ray (x : ℝ → ι → ℝ) (r : ℝ → ℝ) (w : ι → ℝ) : Prop :=
  ∀ i, Tendsto (fun t => x t i - r t * w i) atTop (𝓝 0)

/-- If a coordinate persists, the entire motion approaches a single ray. -/
theorem Diagonal.ray (h : Diagonal x c g μ)
    (hn : ¬∀ i, Tendsto (fun t => x t i) atTop (𝓝 0)) :
    ∃ (j : ι) (w : ι → ℝ) (r e : ℝ → ℝ),
      w ≠ 0 ∧ Bdd r ∧ Fast e ∧
      Tail (fun t => HasDerivAt r (c t j * r t + e t) t) ∧ Ray x r w := by
  classical
  let I := Finset.univ.filter (fun i => ¬Tendsto (fun t => x t i) atTop (𝓝 0))
  have ne : I.Nonempty := by
    obtain ⟨i,hi⟩ := not_forall.mp hn
    exact ⟨i,by simp [I,hi]⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image I μ ne
  have top (i : ι) (lt : μ j < μ i) : Tendsto (fun t => x t i) atTop (𝓝 0) := by
    by_contra ht
    exact lt.not_ge (hmax i (by simp [I,ht]))
  obtain ⟨G,hG,dP,sub⟩ := h.select j (Finset.mem_filter.mp hj).2 top
  let P := mass μ j x
  let r := fun t => √(P t)
  obtain ⟨K,hK,hl⟩ := sub 1 one_pos
  have pos : Tail (fun t => 0 < P t) := hl.mono fun _ h => (mul_pos hK (exp_pos _)).trans_le h
  have rb : Bdd r := by
    obtain ⟨C,hC⟩ := energy_bdd (Finset.univ.filter fun i => μ i = μ j) h.bounded
    exact ⟨√C,hC.mono fun t ht => by
      dsimp [r]; rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (abs_le.mp ht).2⟩
  have ray_i (i : ι) : ∃ w, Tendsto (fun t => x t i - r t*w) atTop (𝓝 0) := by
    by_cases gt : μ j < μ i
    · exact ⟨0,by simpa using top i gt⟩
    obtain ⟨err,he,hd⟩ := ratio_eq (P := P) (b := fun t => c t j) (a := fun t => c t i)
      (e := fun t => g t i) dP (Eventually.of_forall fun _ => rfl) sub hG (h.error i)
      (h.bounded i) (h.ode i)
    have lim : ∃ w, Tendsto (fun t => x t i / r t) atTop (𝓝 w) := by
      rcases lt_or_eq_of_le (le_of_not_gt gt) with l|l
      · obtain ⟨d,hd',hh⟩ := h.gap i j l
        exact ⟨0,(fast_stable_eq (b := fun t => c t i - c t j) he hd hd' hh).zero⟩
      · apply fast_deriv_limit _ he
        filter_upwards [hd] with t ht
        simpa [r,h.same i j l t] using ht
    obtain ⟨w,hw⟩ := lim
    refine ⟨w, (van_mul rb (show Tendsto (fun t => x t i / r t - w) atTop (𝓝 0) by
      simpa using hw.sub_const w)).congr' ?_⟩
    filter_upwards [pos] with t ht
    have rr : 0 < r t := Real.sqrt_pos.mpr ht
    field_simp
  choose w hw using ray_i
  refine ⟨j,w,r,fun t => 2⁻¹*(G t/r t),?_,rb,(lower_scale sub hG).const_mul _,?_,hw⟩
  · intro eq
    apply hn
    intro i
    simpa [eq] using hw i
  · filter_upwards [dP,pos] with t hd ht
    have rr : 0 < r t := Real.sqrt_pos.mpr ht
    convert hd.sqrt ht.ne' using 1
    change c t j * r t + _ = (2 * c t j * P t + G t)/(2*r t)
    field_simp
    have hh : r t ^2 = P t := Real.sq_sqrt ht.le
    nlinarith only [congrArg (fun z => 2*c t j*z) hh]

```

</details>

## Then the length

**Sources** · [analytic identity theorem](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Analytic/Uniqueness.lean#L219) · [lower and upper limits](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Topology/Order/LiminfLimsup.lean#L194)

Test a real number $s$ by setting
$\phi(s)=sC_j(p,sw)$. For a coordinate $i$ with $w_i\ne0$ and $s>0$,

$$
\begin{aligned}
 S(sw)&=\sqrt{1+\sum_\ell s^2w_\ell^2}\ge s|w_i|,\\
 C_j(p,sw)&=(\mu_j-\lambda)q+H S(sw)
 \ge-(\lambda-\mu_j)+h s|w_i|.
\end{aligned}
$$

Here $q\le1$ and the earlier uniform $H\ge h>0$ applies for the frozen prefix. Choose $s>(\lambda-\mu_j)/(h|w_i|)$ positive. Then $\phi(s)>0$, so $\phi$ does not vanish everywhere.

<details>
<summary>Lean 4 · A nonzero value of the test function · SymmetricConjecture2.lean 1058–1085</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1058-L1085)

```lean
theorem test (i : ι) (w : ι → ℝ) (hw : w ≠ 0) :
    ∃ k : ℝ, N.C i (north (κ := κ), k • w) * k ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  change w j ≠ 0 at hj
  obtain ⟨c,hc,h⟩ := N.HMin (κ := κ)
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (eventually_gt_atTop ((N.lam - N.μ i) / (c * |w j|)))).exists
  let a : Data ι κ := (north, south (k • w))
  have b : ‖a‖ ≤ 1 := max_le
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => (show UnitPt (pole : Pt ι) by simp [UnitPt,pole]).norm)
    (south_unit _).norm
  have ha := h a b (fun _ => by norm_num [a,north,pole])
  have hq : N.q a ≤ 1 := by
    rw [q,div_le_one (N.den_pos _),den]; exact le_add_of_nonneg_right (by positivity)
  have hs : k * |w j| ≤ scale (k • w) := by
    rw [show k * |w j| = √(((k • w) j)^2) by simp [Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos hk]]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := fun i => ((k • w) i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)))
  refine ⟨k,mul_ne_zero (ne_of_gt ?_) hk.ne'⟩
  change 0 < (N.μ i - N.lam) * N.q a + N.H a * scale (k • w)
  have h1 := (div_lt_iff₀ (mul_pos hc (abs_pos.mpr hj))).mp hk'
  have h2 := mul_le_mul ha hs (by positivity) (hc.le.trans ha)
  nlinarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr (N.le i))]

end Net
end CSA
end

```

</details>

We use the **analytic identity theorem** on the real line. A real analytic function that is zero on a nonempty open interval is zero on the whole line. One way to see the force of the hypothesis is that, at a boundary of a zero interval, every derivative vanishes by continuity. The convergent power series there extends the zeros across the boundary. Applied to $\phi$, this ensures every open interval contains a level $s$ with $\ell=\phi(s)\ne0$.

At late times with $R(t)=s$, the relation $v(t)-R(t)w\to0$ forces $v(t)$ close to $sw$. Together with $y(t)\to p$ it gives $sC_j(y(t),v(t))$ close to $\ell$. Lean writes this restriction with the filter `𝓟 {t | r t = k}`. Given error $|\ell|/3$, both the coefficient term's error and $|G/(2R)|$ are eventually below that number. Thus $|R'-\ell|<2|\ell|/3$ at every late visit to $s$. The derivative has the fixed sign of $\ell$. If no late visit occurs, this conditional statement still holds.

<details>
<summary>Lean 4 · Finding a one-way test in every interval · SymmetricConjecture2.lean 861–893</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L861-L893)

```lean
theorem localTests {v : ℝ → ι → ℝ} {y : ℝ → Y} {p : Y} (hy : Tendsto y atTop (𝓝 p))
    {C : ι → Y × (ι → ℝ) → ℝ} (hc : ∀ i, ContDiff ℝ ω (C i))
    (hne : ∀ i (w : ι → ℝ), w ≠ 0 → ∃ k : ℝ, C i (p,k • w) * k ≠ 0) :
    Tests v (fun t i => C i (y t,v t)) := by
  intro j r w hw ray a b hab
  let f := fun k : ℝ => C j (p,k • w) * k
  have hf : ContDiff ℝ ω f := by unfold f; fun_prop
  have hn : ∃ k ∈ Ioo a b, f k ≠ 0 := by
    by_contra! h
    obtain ⟨x,hx⟩ := exists_between hab
    obtain ⟨k,hk⟩ := hne j w hw
    apply hk
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      hf.analyticOnNhd (analyticOnNhd_const (v := (0:ℝ))) isPreconnected_univ (mem_univ x)
      (show f =ᶠ[𝓝 x] fun _ => 0 from Eventually.mono (Ioo_mem_nhds hx.1 hx.2) h) (mem_univ k)
  obtain ⟨k,hk,hnk⟩ := hn
  refine ⟨k,hk,f k,hnk,fun ε hp => ?_⟩
  let l : Filter ℝ := atTop ⊓ 𝓟 {t | r t = k}
  have hr : Tendsto r l (𝓝 k) := tendsto_const_nhds.congr'
    (eventually_inf_principal.mpr (Eventually.of_forall fun _ h => Eq.symm h))
  have hv : Tendsto v l (𝓝 (k • w)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have H := ((ray i).mono_left (show l ≤ atTop from inf_le_left)).add (hr.mul_const (w i))
    simpa using H
  have hg := ((hc j).continuous.continuousAt.tendsto.comp
    ((hy.mono_left (show l ≤ atTop from inf_le_left)).prodMk_nhds hv)).mul_const k
  exact eventually_inf_principal.mp ((Metric.tendsto_nhds.mp hg ε hp).mono
    fun t ht => by rwa [Real.dist_eq] at ht)

end CSA
end

```

</details>

By the one-way crossing criterion $R$ has a limit $R_*$. Then $v_i=(v_i-Rw_i)+Rw_i\to R_*w_i$. Write $\bar v$ for the resulting limit, also allowing the earlier case $v\to0$.

<details>
<summary>Lean 4 · Convergence of the scalar length and the full slope · SymmetricConjecture2.lean 777–815</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L777-L815)

```lean
/-- A nonzero drift at a test radius forbids a crossing in one direction. -/
def Tests (x c : ℝ → ι → ℝ) : Prop :=
  ∀ (j : ι) (r : ℝ → ℝ) (w : ι → ℝ), w ≠ 0 → Ray x r w →
    ∀ a b : ℝ, a < b → ∃ k ∈ Ioo a b, ∃ l : ℝ, l ≠ 0 ∧
      ∀ ε > 0, Tail (fun t => r t = k → |c t j * k - l| < ε)

theorem Diagonal.limit (h : Diagonal x c g μ) (H : Tests x c) :
    ∃ w : ι → ℝ, ∀ i, Tendsto (fun t => x t i) atTop (𝓝 (w i)) := by
  by_cases hv : ∀ i, Tendsto (fun t => x t i) atTop (𝓝 0)
  · exact ⟨0,hv⟩
  obtain ⟨j,w,r,e,hw,hr,he,hd,hx⟩ := h.ray hv
  have lim : ∃ l, Tendsto r atTop (𝓝 l) := by
    apply converge hr hd
    intro a b hab
    obtain ⟨k,hk,l,hn,h⟩ := H j r w hw hx a b hab
    refine ⟨k,hk,?_⟩
    have ep := div_pos (abs_pos.mpr hn) (by norm_num : (0:ℝ) < 3)
    have small : Tail (fun t => |e t| < |l|/3) := by
      exact he.zero.abs.eventually_lt_const (by simpa using ep)
    rcases lt_or_gt_of_ne hn with hl|hl
    · right
      filter_upwards [h _ ep,small] with t ht hs eq
      rw [eq]
      have hp := abs_lt.mp (ht eq)
      rw [abs_of_neg hl] at hp hs
      linarith [le_abs_self (e t)]
    · left
      filter_upwards [h _ ep,small] with t ht hs eq
      rw [eq]
      have hp := abs_lt.mp (ht eq)
      rw [abs_of_pos hl] at hp hs
      linarith [neg_le_abs (e t)]
  obtain ⟨l,hl⟩ := lim
  refine ⟨fun i => l*w i,fun i => ?_⟩
  simpa using (hx i).add (hl.mul_const (w i))

end CSA
end

```

</details>

Finally $v_i'=C_i(y,v)v_i+g_i\to C_i(p,\bar v)\bar v_i$. A bounded function whose derivative has a limit has derivative limit zero. Therefore $C_i(p,\bar v)\bar v_i=0$ for every $i$. The frozen prefix has all remaining coordinates zero, so its $G_i$ vanish. The last equations say precisely that $\bar v$ is an equilibrium for the frozen field. Continuity of `south` gives the token limit too.

<details>
<summary>Lean 4 · Classification of every row with a good prefix · SymmetricConjecture2.lean 1200–1258</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1200-L1258)

```lean
def Rest (κ : Type) [Fintype κ] (N : Net ι) (w : ι → ℝ) :=
  ∀ i, N.C i (north (κ := κ),w) * w i = 0

/-- All failures of consensus eventually stay in the negative chart
and have a limit at a rest point of the frozen field. -/
theorem Row.classify (r : Row N y x) (hy : Prior y) :
    Good x ∨ (Tail (fun t => (x t).1 < 0) ∧
      ∃ w, Rest κ N w ∧ Tendsto (fun t => slope (x t)) atTop (𝓝 w)) := by
  obtain ⟨a,ha,h|h⟩ := r.split hy
  · exact Or.inl (r.good hy ha h)
  have hn := h.mono fun _ ht => ht.trans_lt (neg_neg_of_pos ha)
  refine Or.inr ⟨hn,?_⟩
  let v := fun t => slope (x t)
  let c := fun t i => N.C i (y t,v t)
  let g := fun t i => err N i (y t,x t)
  have hi := invBdd (x := x) ha (h.mono fun t ht => le_trans (by linarith : a ≤ -(x t).1) (neg_le_abs _))
  have he : Tail (fun t => ∀ i, c t i = coef N i (y t,x t)) := by
    filter_upwards [hn,eventually_ge_atTop (0:ℝ)] with t ht ht' i
    obtain ⟨e,g'⟩ := chart_inv (r.unit _ ht') ht
    simp only [c,v,Net.C,coef,e,g']
  have D : Diagonal v c g N.μ := by
    constructor
    · intro i
      obtain ⟨B,hB⟩ := hi
      refine ⟨B,?_⟩
      filter_upwards [hB,eventually_ge_atTop (0:ℝ)] with t ht ht'
      change |(x t).2 i / (-(x t).1)| ≤ B
      rw [abs_div]; rw [abs_div,abs_one] at ht
      exact (div_le_div_of_nonneg_right ((r.unit t ht').snd i) (abs_nonneg _)).trans ht
    · intro i
      have A := hy.ball r.unit
      obtain ⟨B,hB⟩ := ((bconst (N.μ i - N.lam)).mul (onBall N.q_cd.continuous A)).add
        ((onBall N.H_cd.continuous A).mul hi)
      exact ⟨B,(he.and hB).mono fun _ ht => by dsimp only; rw [ht.1 i]; exact ht.2⟩
    · exact fun i => ⟨_,localOrigin hy.lim (N.C_cd i).continuous⟩
    · exact fun i => (N.Gfast hy r.unit i).bmul hi
    · intro i
      filter_upwards [he,hn,eventually_ge_atTop (0:ℝ)] with t ht h0 h1
      rw [ht i]; exact r.quot _ _ h1 h0.ne
    · intro i j e t
      simp only [c,Net.C,e]
    · intro i j hij
      obtain ⟨b,hb,hb'⟩ := N.qMin (κ := κ)
      refine ⟨(N.μ j-N.μ i)*b,mul_pos (sub_pos.mpr hij) hb,?_⟩
      filter_upwards [he,hy.ball r.unit] with t ht ht'
      rw [ht i,ht j]; unfold coef
      nlinarith [mul_le_mul_of_nonneg_left (hb' _ ht') (sub_nonneg.mpr hij.le)]
  obtain ⟨w,hw⟩ := D.limit (localTests hy.lim N.C_cd N.test)
  have L := tendsto_pi_nhds.mpr hw
  refine ⟨w,?_,L⟩
  intro i
  have H := (((N.C_cd i).continuous.tendsto _ |>.comp
    (hy.lim.prodMk_nhds L)).mul (hw i)).add (D.error i).zero
  rw [add_zero] at H
  exact zero_deriv_limit (D.bounded i) (D.ode i) H

end CSA
end

```

</details>

**What remains.** We have not excluded these opposite-side limits. In the two-arrow example there really was one. To obtain an almost-everywhere statement we now compare different solutions following the same prefix.

---

[All chapters](README.md) · [Previous](03-rows.md) · [Next](05-volume.md) · [Printable guide](consensus-guide.pdf)
