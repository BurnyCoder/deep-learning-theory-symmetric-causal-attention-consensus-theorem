import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Symmetric causal attention

A formal proof of the symmetric case of Conjecture 2 of
Karagodin, Polyanskiy and Rigollet, *Clustering in Causal Attention Masking*,
NeurIPS 2024, Section 4.  https://arxiv.org/abs/2411.04990

The main result is `CSA.symmetric_conjecture_two` at the end of the file.
For the model in the original coordinates see sections 24–26. All time
derivatives at zero are ordinary two-sided derivatives. The dynamics and
uniqueness claim only concern nonnegative times.
-/

/-! ## 1. Scalar barriers, one-way level crossings and exponential estimates -/

noncomputable section
open Filter Topology Set Real
namespace CSA
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev Tail (p : ℝ → Prop) := ∀ᶠ t in (atTop : Filter ℝ), p t
abbrev Often (p : ℝ → Prop) := ∃ᶠ t in (atTop : Filter ℝ), p t

def Bdd (f : ℝ → ℝ) : Prop := ∃ C : ℝ, Tail (fun t => |f t| ≤ C)

def Fast (f : ℝ → ℝ) : Prop := ∃ r : ℝ, 0 < r ∧ Tail (fun t => |f t| ≤ exp (-r*t))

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

theorem fast_scale {f : ℝ → ℝ} {a : ℝ} (_ha : 0 < a) (h : Tail (fun t => |f t| ≤ exp (-a*t)))
    {g : ℝ → ℝ} {b : ℝ} (hb : b < a) (hg : Tail (fun t => exp (-b*t) ≤ g t)) :
    Fast (fun t => f t / g t) := by
  refine ⟨a-b,sub_pos.mpr hb, ?_⟩
  filter_upwards [h,hg] with t hf hgt
  rw [abs_div, show -(a-b)*t = -a*t - (-b*t) by ring,exp_sub]
  exact div_le_div₀ (exp_pos _).le hf ((exp_pos _)) (hgt.trans (le_abs_self _))

end CSA
end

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

theorem lower_scale {P : ℝ → ℝ} (h : ∀ r : ℝ, 0 < r → ∃ K : ℝ, 0 < K ∧
    Tail (fun t => K * exp (-r*t) ≤ P t)) {f : ℝ → ℝ} (hf : Fast f) :
    Fast (fun t => f t / √(P t)) := by
  obtain ⟨a,ha,hh⟩ := hf
  obtain ⟨K,hK,hP⟩ := h (a/2) (half_pos ha)
  apply fast_scale ha hh (half_lt_self ha)
  filter_upwards [hP,(dexp (half_pos ha)).eventually_le_const hK] with t ht hs
  have H := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans ht)
  simpa [← sq,Real.sqrt_sq (exp_pos _).le] using H

def energy (s : Finset ι) (x : ℝ → ι → ℝ) (t : ℝ) := ∑ i ∈ s, (x t i)^2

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

theorem quad_smul (B : Form E) (r : ℝ) (x y : E) :
    B (r • x) (r • y) = r^2 * B x y := by
  simp [map_smul]; ring

theorem quad_deriv (B : Form E) (h : ∀ x y, B x y = B y x) {u : ℝ → E} {t : ℝ} {a : E}
    (hu : HasDerivAt u a t) :
    HasDerivAt (fun s => B (u s) (u s)) (2 * B (u t) a) t := by
  convert (B.hasFDerivAt.comp_hasDerivAt t hu).clm_apply hu using 1
  simp only [Function.comp_apply, h a (u t), two_mul]

variable [ProperSpace E]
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

def velocity (N : Net ι) (u : Config ι n) : Config ι n :=
  fun i => N.vel ((fun j => u (before i j)),u i)
theorem System.bound {X : ℝ → Config ι n} (r : System N X) :
    ∀ t ≥ 0, ‖X t‖ ≤ 1 := fun _ ht =>
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ((r i).unit _ ht).norm
theorem System.vector {X : ℝ → Config ι n} (r : System N X) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt X (velocity N (X t)) t := hasDerivAt_pi.mpr fun i => (r i).vector _ ht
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

theorem system_unique {Y : ℝ → Config ι n} (h : System N X) (k : System N Y)
    (e : X 0 = Y 0) (t : ℝ) (ht : 0 ≤ t) : X t = Y t := by
  obtain ⟨_,_,H⟩ := dep N n ht
  simpa [e] using H X Y h k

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

theorem raw_consensus (N : Net ι) (n : ℕ) :
    ∀ᵐ u ∂Law ι n, lead N (seed (u 0)) ≠ 0 ∧
      ∀ i, Tendsto (fun t => solution N u t i) atTop (𝓝 (target N (seed (u 0)))) := by
  simpa only [(solve N n).init] using symmetric_consensus (solve N n)
end CSA
end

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

/-! ## 25. The original causal attention equation in an inner product space -/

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

/-- Self and predecessor weights share the same softmax denominator. -/
def drive (β : ℝ) (Q K V : E →ₗ[ℝ] E) (x : Fin (n+1) → E) (i : Fin (n+1)) : E :=
  let w := fun j => exp (bilinear β Q K (x i) (x j))
  let D := w i + ∑ j : Fin i.val, w (before i j)
  (w i / D) • V (x i) + ∑ j : Fin i.val, (w (before i j) / D) • V (x (before i j))

def drift (β : ℝ) (Q K V : E →ₗ[ℝ] E) (x : Fin (n+1) → E) (i : Fin (n+1)) : E :=
  drive β Q K V x i - ⟪x i,drive β Q K V x i⟫_ℝ • x i

/-- The continuous causal attention equation, with time in [0,∞).
The paths are defined on ℝ to let us take ordinary derivatives at zero.
Only their restriction to nonnegative time enters the conclusions. -/
structure CSAFlow (β : ℝ) (Q K V : E →ₗ[ℝ] E) (u : Fin (n+1) → Sph E)
    (x : ℝ → Fin (n+1) → E) : Prop where
  init : ∀ i, x 0 i = (u i).val
  unit : ∀ i t, 0 ≤ t → ‖x t i‖ = 1
  ode : ∀ i t, 0 ≤ t → HasDerivAt (fun s => x s i) (drift β Q K V (x t) i) t

variable {β : ℝ} {Q K : E →ₗ[ℝ] E} {R : E ≃L[ℝ] Pt ι} {u : Fin (n+1) → Sph E}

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
