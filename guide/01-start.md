[All chapters](README.md) · [Next](02-flow.md) · [Printable guide](consensus-guide.pdf)

# How one token steers the others

Imagine two arrows of length one, both starting at the same point. The first arrow stays put. The second tries to turn toward the first without changing its length. If the second arrow points exactly backward, the part of the pull that would turn it vanishes. Does this single unfortunate arrangement spoil the prediction that the arrows will line up?

We will solve that example, then let every arrow move. An arrow in an ordered list is called a **token** here. The rule that assigns each token a share of the pull from each token it can see is called **attention**. It is **causal** because the list has an order and no token sees a later one. It is **self-attention** because the list supplies its own inputs, including the current token. The positions in this list are fixed. Time measures how long the rule has been running.

The starting skills we assume are reading numbers, arithmetic, and comparing sizes. We will state the general mathematical results we use as tools. We will unpack the reasoning specific to this proof, including the steps hidden by short commands in its computer-checked version.

## From numbers to arrows

**Sources** · [Axler, Linear Algebra Done Right, chs. 1–3 and 6](https://linear.axler.net/)

A **real number** is a point on the number line. Write $\mathbb R$ for all such points and $|a|$ for the distance of $a$ from zero. A **variable** is a name for a number or other object. Juxtaposition means multiplication, $a^2=aa$, and $\sqrt a$ for $a\ge0$ is the nonnegative number whose square is $a$. In $a_j$, the label $j$ is an **index** that picks out one entry. A **sum** $\sum_{j=1}^k a_j$ adds the entries with indices $1,\ldots,k$. With no indices it is zero.

A **vector** $x=(x_1,\ldots,x_d)$ is a list of $d$ real numbers called coordinates. Visualize these as the steps along $d$ perpendicular axes from a common starting point. We write $\mathbb R^d$ for this space. Add vectors one coordinate at a time. To multiply by a number, called a **scalar**, multiply every coordinate by it. The zero vector has all coordinates zero.

The **dot product**, also called the real **inner product** in these coordinates, is a number. The **norm** is length.

$$
\langle x,y\rangle=\sum_{a=1}^d x_a y_a,\qquad
\|x\|=\sqrt{\langle x,x\rangle},\qquad
\|x-y\|=\text{distance between }x\text{ and }y.
$$

Expanding the squares gives

$$
\begin{aligned}
\|x-y\|^2
 &=\sum_a(x_a-y_a)^2 \\
 &=\sum_a(x_a^2-2x_ay_a+y_a^2)\\
 &=\|x\|^2-2\langle x,y\rangle+\|y\|^2.
\end{aligned}
$$

A **set** is a collection of objects. We write $x\in S$ for membership, $x\notin S$ for nonmembership, and $\{x:\text{condition}\}$ for all objects satisfying a condition. We call a set finite if it has some finite number of elements and **countable** if we can list all its elements with indices $0,1,2,\ldots$, allowing a finite list too.

The unit sphere is the set of vectors of length one. For two of them this distance squared is $2-2\langle x,y\rangle$. A nonnegative square gives $\langle x,y\rangle\le1$. Replacing $y$ by $-y$ gives $\langle x,y\rangle\ge-1$. Equality at either end means identical or opposite arrows, respectively. If the dot product is zero the arrows are **orthogonal** (perpendicular). For nonzero $x$, **normalization** keeps its direction and makes its length one, since

$$
\mathcal N(x)=x/\|x\|,\qquad
\|\mathcal N(x)\|^2=\sum_a x_a^2/\|x\|^2=\|x\|^2/\|x\|^2=1.
$$

A **function** $f$ assigns one output $f(x)$ to each allowed input $x$. The arrow in $f:E\to F$ specifies the allowed input and output spaces. A **linear map** satisfies $V(ax+by)=aVx+bVy$. A **matrix** is an array of numbers representing such a map. Its output coordinate $a$ is $\sum_b V_{ab}x_b$. The identity $I$ leaves every vector unchanged. The transpose $V^\top$ exchanges the two indices. Therefore

$$
\langle Vx,y\rangle
=\sum_{a,b}V_{ab}x_b y_a
=\sum_b x_b\sum_a V_{ab}y_a
=\langle x,V^\top y\rangle .
$$

We call $V$ **symmetric** when $V^\top=V$. This condition on the transformation of arrows will be crucial. The shares assigned to different tokens can be very unequal.

## From a pull to a turn

**Sources** · [OpenStax, Calculus I, §§3.1–3.3 and 3.6](https://openstax.org/books/calculus-volume-1/pages/3-3-differentiation-rules) · [the chain rule](https://openstax.org/books/calculus-volume-1/pages/3-6-the-chain-rule)

A path $x(t)$ assigns a vector to each time $t$. Saying $f(t)$ tends to $c$ as $t$ tends to infinity means that for every allowed error $\varepsilon>0$ there is some time $T$ after which $\|f(t)-c\|<\varepsilon$ for every $t\ge T$. A limit at a finite point means the error becomes small whenever the input is sufficiently close to that point, excluding the point itself. A function is **continuous** if this limit equals its value there.

The derivative $x'(t)$ or $\dot x(t)$ is the limit of $(x(t+h)-x(t))/h$ as nonzero $h$ tends to zero. It is velocity. A differential equation here specifies that velocity at each state. A solution is a path with those derivatives and the prescribed start. We differentiate vectors coordinate by coordinate. For scalar functions write $f_h=f(t+h)$ and $f=f(t)$, and likewise for $g$. Subtracting and adding $fg_h$ gives

$$
\frac{f_h g_h-fg}{h}
=\frac{(f_h-f)g_h+f(g_h-g)}{h}
=\frac{f_h-f}{h}g_h+f\frac{g_h-g}{h}.
$$

Taking limits gives the product rule $(fg)'=f'g+fg'$. To divide, write $u=f/g$ where $g\ne0$. Differentiate $ug=f$ and isolate $u'$.

$$
 u'g+ug'=f',\qquad u'g=f'-ug',\qquad
 u'=\frac{f'-ug'}g
 =\frac{f'-(f/g)g'}g=\frac{gf'-fg'}{g^2}.
$$

The **chain rule** multiplies the rate of change with respect to an intermediate input by the rate of change of that input. Thus $(f(g(t)))'=f'(g(t))g'(t)$. We use these elementary calculus rules throughout.

For a unit vector $x$ and a proposed pull $h$, the component along $x$ is $\alpha x$ where $\alpha=\langle x,h\rangle$. Indeed,

$$
\langle x,h-\alpha x\rangle
=\langle x,h\rangle-\alpha\langle x,x\rangle=\alpha-\alpha=0 .
$$

The remaining component is **tangent** to the sphere. With $\dot x=h-\alpha x$ the derivative of squared length is

$$
\begin{aligned}
\frac{d}{dt}\|x\|^2
 &=\sum_a (x'_ax_a+x_ax'_a)=2\langle x,\dot x\rangle\\
 &=2\langle x,h\rangle-2\alpha\langle x,x\rangle
 =2\alpha(1-\|x\|^2).
\end{aligned}
$$

The derivative is zero on the sphere. Later we prove that a solution starting there cannot leave. A zero derivative at one instant alone would be insufficient.

## A complete example with two tokens

**Sources** · [OpenStax, mean value theorem](https://openstax.org/books/calculus-volume-1/pages/4-4-the-mean-value-theorem) · [Karagodin, Polyanskiy and Rigollet, §4, identity values](https://arxiv.org/pdf/2411.04990#page=5) · [exponential function](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Complex/Exponential.lean#L191-L237) · [its derivative](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean#L263)

Take the pull to be the average of all visible tokens, including oneself. Write $a$ for the first token. It sees only itself and $\dot a=a-\langle a,a\rangle a=a-a=0$. A differentiable function with zero derivative on an interval is constant there by the mean value theorem. That theorem says the change over any interval equals its length times a derivative at some interior point.

Write $x$ for the second token and $c=\langle a,x\rangle$ for its alignment. Here and below a fixed vector may be moved through a derivative by expanding the dot product. The equations become

$$
\begin{aligned}
 h&=(a+x)/2, &
 \alpha&=(\langle x,a\rangle+\langle x,x\rangle)/2=(c+1)/2,\\
 x'&=(a+x)/2-(c+1)x/2=(a-cx)/2,\\
 c'&=\langle a,x'\rangle
 =(\langle a,a\rangle-c\langle a,x\rangle)/2=(1-c^2)/2.
\end{aligned}
$$

At $c=-1$ we have $x=-a$ and $a-cx=a-(-1)(-a)=0$. This is a stationary solution, also called an **equilibrium**. At $c=1$ the same holds with $x=a$. For $-1<c(0)<1$, we have $c'\ge0$ since $|c|\le1$, so $1+c>0$ throughout. To solve the equation put $r=(1-c)/(1+c)$. Then

$$
\begin{aligned}
 r'&=\frac{(-c')(1+c)-(1-c)c'}{(1+c)^2}\\
   &=\frac{-2c'}{(1+c)^2}
    =-\frac{1-c^2}{(1+c)^2}
    =-\frac{(1-c)(1+c)}{(1+c)^2}=-r .
\end{aligned}
$$

The exponential $e^t=\exp(t)$ is the positive function with value one at zero and derivative equal to itself. It obeys $e^{s+t}=e^s e^t$ and $e^{-t}=1/e^t\to0$ as $t$ grows. Thus $(e^t r)'=e^t(r+r')=0$ and $r(t)=e^{-t}r(0)$. Solving $r+rc=1-c$ gives $(1+r)c=1-r$, hence $c=(1-r)/(1+r)\to1$. Finally $\|x-a\|^2=2-2c\to0$. For $a=(1,0)$ and $x(0)=(0,1)$, $r(0)=1$. At the time when $e^t=3$, $r=1/3$, $c=(2/3)/(4/3)=1/2$ and $\|x-a\|=1$.

This classroom example is a direct calculation. The formal proof below handles it as part of a general theorem. It does not contain a separate declaration for this formula.

## Arbitrary scores and the prediction

**Sources** · [Karagodin, Polyanskiy and Rigollet, equation (CSA) and Conjecture 2](https://arxiv.org/pdf/2411.04990#page=5) · [Axler, ch. 7](https://linear.axler.net/) · [Tao, An Introduction to Measure Theory, §1.7](https://terrytao.wordpress.com/wp-content/uploads/2012/12/gsm-126-tao5-measure-book.pdf) · [formal statement](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L3133-L3144)

Now $x_i$ means the **whole** vector at list position $i$. Use $x_{ia}$ for its coordinate $a$. There are $N\ge1$ positions. The prefix of position $i$ consists of the earlier positions $1,\ldots,i-1$. Fix three linear maps $Q,K,V$ on the same space and a real number $\beta$. A **score** assigns the number $s_{ij}=\beta\langle Qx_i,Kx_j\rangle$ to a visible pair. Equivalently $s_{ij}=x_i^\top A x_j$ with $A=\beta Q^\top K$. Every real square $A$ occurs by choosing $\beta=1,Q=I,K=A$.

Exponentiate each score and divide by the sum. This operation is called **softmax**. Define

$$
\begin{aligned}
 w_{ij}&=e^{s_{ij}}, & D_i&=\sum_{k=1}^i w_{ik}, & p_{ij}&=w_{ij}/D_i,\\
 h_i&=\sum_{j=1}^i p_{ij} Vx_j, & \alpha_i&=\langle x_i,h_i\rangle, &
 \dot x_i&=h_i-\alpha_i x_i .
\end{aligned}
$$

Every $w_{ij}>0$, so $D_i>0$, $p_{ij}>0$ and $\sum_{j=1}^i p_{ij}=(\sum_j w_{ij})/D_i=D_i/D_i=1$. The map $V$ transforms the vectors whose weighted average makes the pull. Setting $\beta=0$ gives $w_{ij}=1$ and $p_{ij}=1/i$. Together with $V=I$ this recovers the example above.

A **subspace** contains zero and is closed under addition and multiplication by numbers. A **basis** is a list of vectors such that every vector in the space has exactly one expression as a sum of scalar multiples of that list. Its size is the **dimension**. An **orthonormal** basis consists of unit vectors perpendicular to one another.

An **eigenvector** of $V$ is a nonzero vector $v$ for which $Vv=\mu v$. Its scale factor $\mu$ is an **eigenvalue**. All vectors obeying that equation, including zero, form its **eigenspace**. The real spectral theorem, a tool from linear algebra, gives an orthonormal basis of eigenvectors for every symmetric $V$. In that basis the matrix is **diagonal**, meaning it multiplies the coordinates separately.

Let $\lambda$ be the largest eigenvalue, $L$ its eigenspace and $m$ its dimension. **Orthogonal projection** $P$ onto $L$ keeps the coordinates belonging to $\lambda$ and sets all others to zero. The discarded part is perpendicular to every vector in $L$. For $V=\operatorname{diag}(2,2,-1)$ and $x=(3,4,12)/13$, we have $\|x\|^2=(9+16+144)/169=1$, $Px=(3,4,0)/13$, $\|Px\|=5/13$ and $\mathcal N(Px)=(3,4,0)/5$.

**Almost every** means the exceptions occupy zero area under the following way of measuring starts. Give each sphere its ordinary surface area, with the whole sphere rescaled to mass one if desired, and choose each point independently. The resulting rule assigns a product of the individual masses to independent restrictions on the tokens. A set of mass zero is called **null**. A single prescribed point on a circle is null even though it exists. In the example the forbidden second arrow depends on the first one.

**Theorem 1 in words.** Fix the scores and a symmetric $V$ with $\lambda>0$ and $m\ge2$. For every finite positive list length and **every** initial list of unit vectors, a solution exists for all $t\ge0$ and is unique there. For **almost every** initial list, $Px_1(0)\ne0$ and every token tends to

$$
 \xi=\mathcal N(Px_1(0))=\frac{Px_1(0)}{\|Px_1(0)\|}.
$$

This shared limit is **consensus**. The exceptions may depend on the fixed scores. The statement says nothing about a particular number of steps of a trained network. The original paper calls this direction the “normalized $L$-component” in [Conjecture 2](https://arxiv.org/pdf/2411.04990#page=5). The **perpendicular complement** $L^\perp$ consists of vectors perpendicular to every vector in $L$. The displayed subscript there reads $L^\perp$, in tension with the words. We follow the words and [DeepMind's reading, item 9](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/README.md). Projecting onto the perpendicular complement would already fail for $V=I$, where the complement contains only zero.

## Reading a mathematical proof in Lean

**Sources** · [Theorem Proving in Lean 4, chs. 3–5](https://lean-lang.org/theorem_proving_in_lean4/Tactics/) · [Mathematics in Lean, Logic](https://leanprover-community.github.io/mathematics_in_lean/C03_Logic.html) · [Lean tactics reference](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/)

Lean is a language in which a **type** tells you what kind of thing an expression is. A **proposition** is a claim. A proof supplies an expression of the type corresponding to that claim. Lean's small checking component, its **kernel**, checks these expressions. **Mathlib** is a collection of definitions and proofs we can use. The Lean file calls its collection of local names `CSA`.

- `x : E` says that $x$ has type $E$. `f x y` applies a function to two inputs. `fun x => e` makes a function whose output is expression `e`. `def` assigns a name, `abbrev` a readily unfolded name, and `:=` introduces its value or proof.
- `∀` means for every, `∃` means there exists, `→` between propositions means implies, `∧` means both, `∨` means at least one, `¬` means negation, and `↔` means each implies the other. `⟨a,b⟩` can give both parts of a conjunction or a witness and a proof about it. `h.1` and `h.2` extract parts.
- A `structure` is a list of named fields. When its type is `Prop` the fields are requirements. A name after a dot often selects a field or invokes a theorem on a previous result. `{...}` marks arguments normally inferred, `[...]` asks Lean to find available structure, and `variable` sets up parameters for later declarations. A `namespace` groups names. `open` shortens them.
- `theorem` starts a proved claim. The claim still to prove is the **goal**. A **tactic** is a command that constructs a proof by solving goals or reducing them to smaller ones. `by` starts these commands. The Lean manual describes `intro` as a tactic “which introduces a hypothesis” ([chapter 5](https://lean-lang.org/theorem_proving_in_lean4/Tactics/)). `exact` gives a complete proof. `apply` uses a result and leaves its premises to prove. `refine` supplies a partial proof with holes `?_`. `have` records an intermediate fact. `let` names an expression. `obtain` unpacks a known result.
- `rw [h]` substitutes using the equality $h$ and `← h` reverses it. `rfl` closes an equality by definition. `simp` uses simplification rules, `simp only` restricts those rules, and `simpa using` simplifies a supplied fact and the goal to match. `ring` checks a polynomial identity by expansion. `field_simp` clears denominators with the needed nonzero facts. `linarith` combines linear equalities and inequalities, `nlinarith` also derives polynomial consequences, `positivity` checks signs, and `omega` handles integer and natural number arithmetic.
- `constructor` splits a claim into parts. `rcases` splits cases or extracts components. `by_contra` assumes failure to derive a contradiction. A bullet `·` focuses on one goal. `<;>` applies a command to all goals produced by the preceding command. `ext` proves objects equal by checking coordinates. `fun_prop` assembles facts such as continuity from known rules. `noncomputable` permits definitions that need not execute as algorithms.

The proof source starts with `import` commands loading these tools. Its numerical command budget is a constraint on proof construction and has no mathematical content. The code blocks (expandable on GitHub and linked in the PDF) reproduce the original file, arranged in teaching order. Read the mathematics first. To run the code, use the whole file in its original order, since blocks share names and assumptions.

<details>
<summary>Lean 4 · Opening the library and namespace · SymmetricConjecture2.lean 1–32</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L1-L32)

```lean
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

```

</details>

`Fin k` means indices from zero through $k-1$. The number of tokens, written $N$ in this guide and $n$ in the paper, is Lean's `n+1`. Its token $i$ is Lean's index $i-1$, with exactly $i-1$ earlier indices. `Sph E` groups a vector with evidence of unit length, `.val` removes that evidence, `•` is scalar multiplication, and `⟪x,y⟫_ℝ` is the real inner product. `HasDerivAt f v t` asserts $f'(t)=v$. Source paths have values at negative times so the derivative at zero is ordinary and two-sided. The claimed motion and uniqueness concern only nonnegative times.

For example, if the paper uses three tokens, the index type is `Fin 3`. The last token has Lean index $2$. Its prefix has type `Fin 2`, so the two earlier tokens have indices $0$ and $1$. Its denominator is

$$
 D_3=w_{33}+(w_{31}+w_{32})=\exp(s_{33})+\exp(s_{31})+\exp(s_{32}).
$$

The symbol $\sum$ in Lean performs a finite sum. Read `drive` by splitting $D_i=w_{ii}+\sum_{j<i}w_{ij}$ and $h_i=(w_{ii}/D_i)Vx_i+\sum_{j<i}(w_{ij}/D_i)Vx_j$. Its `before` inserts an earlier index into the full list. `drift` subtracts the radial component. The three fields of `CSAFlow` give the start, unit length, and the differential equation.

<details>
<summary>Lean 4 · The actual equation and the three solution requirements · SymmetricConjecture2.lean 2968–3005</summary>

[View this passage in the checked source](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L2968-L3005)

```lean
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

```

</details>

**How to follow the argument.** First we choose coordinates and construct a solution. We track one token at a time. Once the earlier tokens line up, the next one either joins them or settles on the opposite side. We prove that the second outcome uses a null set of starts. Finally we combine the rows and return to the original coordinates. The last chapter separates what else the paper proves on paper from what is checked in Lean.

---

[All chapters](README.md) · [Next](02-flow.md) · [Printable guide](consensus-guide.pdf)
