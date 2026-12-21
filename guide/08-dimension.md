[All chapters](README.md) · [Previous](07-deepmind.md) · [Next](09-spacing.md) · [Printable guide](consensus-guide.pdf)

# How large can the exceptional set be?

## Three directions that defeat a familiar test

**Sources** · [Paper, example after the prior results](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L162-L171) · [Wendel, geometric probability](https://doi.org/10.7146/math.scand.a-10655) · [Yi, Theorem 6.4](https://arxiv.org/pdf/2611.39030#page=12) · [Angles on the unit circle](https://openstax.org/books/calculus-volume-1/pages/1-3-trigonometric-functions)

The checked argument ends in Chapter 7. These last three chapters work through the mathematical results outside the Lean development. Their paper links identify the derivations in a fixed version of the manuscript.

From here on, $n$ denotes the number of tokens, $d$ the number of coordinates in each token and $m$ the dimension of the leading space. Lengths are Euclidean unless otherwise specified. Take three tokens with four coordinates and $V$ diagonal with entries $1,1,1/2,-1$. The first two coordinates form the leading plane. Let $P$ keep these coordinates and set the others to zero. A **common open half-plane** means all three projections have positive dot product with the same vector. When each projection is nonzero, normalize it to unit length. The test now asks whether the three points fit in an open semicircle, one half of a circle without its endpoints.

A uniform point on the sphere has nonzero projection almost surely. Rotating the first two axes leaves its distribution unchanged, so the projected angle is uniform. In particular every semicircle has probability $1/2$. Independence survives because we apply this operation separately to each token. Ties and exactly opposite points have probability zero, since with one angle fixed a specified second angle has probability zero.

Starting at one specified point, the chance the other two fall in the next half-turn is $(1/2)(1/2)=1/4$. Two different starting points cannot both work. Each would need to lie less than a half-turn ahead of the other, while the two forward distances sum to a full turn. If all three fit, the first point in their covering semicircle works. Thus the test succeeds with probability $3/4$ and fails with probability $1-3/4=1/4$. This is Wendel's formula here. For failure event $F$ and nonconsensus $B$, the conditional probability $\Pr(B\mid F)$ is the fraction of $F$ that belongs to $B$. Theorem 1 gives
$$
0\le \Pr(B\mid F)=\frac{\Pr(B\cap F)}{\Pr(F)}
  \le \frac{\Pr(B)}{1/4}=\frac0{1/4}=0 .
$$
The probability $1/4$ concerns a whole family of triples. Prescribing three exact angles has probability zero. The same calculation would then divide by zero, so it cannot certify that particular initialization.

## How to count the free coordinates

**Sources** · [Paper, Theorems 2 and 3](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L206-L237) · [Falconer, Chapter 2](https://www.ma.imperial.ac.uk/~jswlamb/M345PA46/F03%20chap%202.pdf) · [Countable subcovers](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Topology/Bases.lean#L822)

A **curve** is a path described by one real parameter. A single point and a whole smooth curve can both have zero area in the plane. To distinguish them, cover a set by pieces of diameter at most $\delta$. Diameter is the supremum of distances within a piece. For $s\ge0$, add the $s$th powers of the diameters of the nonempty pieces (count each as one when $s=0$), minimize by taking the infimum over countable covers, then let $\delta$ decrease to zero. Up to a constant this gives the Hausdorff measure from Chapter 5. The **Hausdorff dimension** is the infimum of $s$ for which the result is zero.

We use three facts. An open ball in $D$ real coordinates has dimension $D$. A countable union has dimension the supremum of the dimensions of its members. A Lipschitz map cannot increase dimension, since multiplying each diameter by at most $K$ multiplies the cost by at most $K^s$. Applying this last fact in both directions gives equality if the inverse is also Lipschitz. Local versions suffice by covering with countably many smaller patches.

A **chart** gives reversible coordinates on one patch. At least one coordinate of a unit vector is nonzero. Near that vector keep its sign and reconstruct that coordinate as
$$
x_j=\operatorname{sign}(x_j)\sqrt{1-\sum_{a\ne j}x_a^2}.
$$
The square root has bounded derivative on smaller patches away from zero. Thus one sphere gives $d-1$ free coordinates and $n$ spheres give $D=n(d-1)$. A space locally described by such smooth coordinates is a **smooth manifold**. A deficit in dimension relative to $D$ is called **codimension**.

**Theorem 2, mathematical proof.** Assume $n\ge2$ and the hypotheses of Theorem 1 for the dimension bound. Count as exceptional any list with $Px_1(0)=0$ or some token failing to converge to the predicted direction at an exponential rate. The first condition leaves the first token on a sphere in $d-m$ coordinates. If $d=m$ this is impossible. Otherwise it leaves
$$
(d-m-1)+(n-1)(d-1)=n(d-1)-m
$$
coordinates. For the other failures we will lose at least $m-1$ coordinates.

## A graph for points that stay nearby

**Sources** · [Paper, local graph lemma](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L655-L685) · [Axler, Chapters 5 and 8](https://linear.axler.net/LADR4e.pdf) · [Teschl, linear systems and flows](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) · [Related saddle avoidance](https://arxiv.org/abs/1605.00405)

In this chapter a derivative of a map from a chart to itself is a square matrix. Its eigenvalues tell us how a small displacement changes to first order. We call a point $p$ **fixed** by a map $G$ when $G(p)=p$. A **flow** sends an initial point to its state a given time later. Let $G$ advance one time unit. The smooth equation on our compact manifold admits solutions in both time directions and depends smoothly on the start. Running for time $-1$ gives the smooth inverse. Such a map is a **diffeomorphism**. A stationary state $p$ satisfies $G(p)=p$. In coordinates centered there write $G(x)=Mx+R(x)$, where $M$ is its derivative and $DR(0)=0$.

For a real matrix, complex eigenvalues come in conjugate pairs $a\pm ib$ with $i^2=-1$. Their size, or modulus, is $\sqrt{a^2+b^2}$. For a $D$-dimensional matrix, a **block** is a rectangular part of its array. In a block diagonal matrix the square blocks along the diagonal act on separate sets of coordinates, with all entries outside them zero. The **real Jordan form** chooses a basis in which each diagonal block is a real number or a planar rotation times a stretch. In two coordinates the rule $(x,y)\mapsto(ax-by,bx+ay)$ multiplies squared length by $a^2+b^2$, since $(ax-by)^2+(bx+ay)^2=a^2x^2-2abxy+b^2y^2+b^2x^2+2abxy+a^2y^2$. Repetitions may be linked by entries just above those blocks. A linked string is a chain. Scaling its successive basis vectors by $1,\epsilon,\epsilon^2,\ldots$ changes each link from $1$ to $\epsilon$, since $\epsilon^{j+1}/\epsilon^j=\epsilon$. The diagonal blocks stay unchanged. These block descriptions follow from the real Jordan form of a linear map, applied here to the derivative.

Group the $k$ directions of modulus above one together as $u$, the others as $c$. Count all copies, with two real dimensions per complex pair. Without links the first group expands lengths by at least the smallest expanding modulus $r>1$ and the other by at most one. Choose $1<b<a<r$ and make the links have norm below $\min(r-a,b-1)$. The triangle inequalities give $\|M_u h\|\ge a\|h\|$ and $\|M_c h\|\le b\|h\|$. Use $\|(u,c)\|=\max(\|u\|,\|c\|)$ for the combined norm.

Choose $0<\delta<(a-b)/2$. On a small bounded ball the derivative of $R$ has norm below $\delta$, so differences of $R$ have norm at most $\delta$ times the original distance. If the difference $(h_u,h_c)$ between two points satisfies $\|h_u\|\ge\|h_c\|$, their image difference obeys
$$
\begin{aligned}
\|h'_u\|&\ge a\|h_u\|-\delta\max(\|h_u\|,\|h_c\|)=(a-\delta)\|h_u\|,\\
\|h'_c\|&\le b\|h_c\|+\delta\|h_u\|\le(b+\delta)\|h_u\|.
\end{aligned}
$$
Since $a-\delta>b+\delta>1$, the comparison repeats. A nonzero difference would grow by at least $(a-\delta)^j$ in $j$ steps, impossible if both points stay in the ball. Thus among points that stay, equal $c$ means equal $u$, and distinct $c$ give $\|h_u\|<\|h_c\|$. These points form a graph $u=f(c)$ with Lipschitz constant at most one over a subset of $D-k$ real coordinates.

## Applying the graph argument to every failing prefix

**Sources** · [Paper, upper bound](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L687-L716) · [Countable subcovers](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Topology/Bases.lean#L822) · [Lipschitz images and dimension](https://www.ma.imperial.ac.uk/~jswlamb/M345PA46/F03%20chap%202.pdf) · [Negative-side limit](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/f3f0450742c90333135340a37d10726942c03bc9/SymmetricConjecture2.lean#L720-L800) · [Saddle avoidance for maps, Lee et al.](https://arxiv.org/abs/1710.07406)

Assume $Px_1(0)\ne0$. Take the earliest failing token $i$. Chapter 3 gives exponential convergence for the first token, so $i\ge2$. Chapter 4 shows that the prefix converges to a stationary point. For a leading coordinate perpendicular to $\xi$, the negative-side slope $v_a$ there satisfies $\dot v_a=HS(v)v_a$, where $H=\lambda\sum_{j<i}p_{ij}u_j>0$ and $S(v)=\sqrt{1+\|v\|^2}$. Being stationary forces $v_a=0$. Vary just the last row. The product rule gives
$$
\delta(HS(v)v_a)=\delta(HS(v))\,0+HS(v)\,\delta v_a .
$$
The coefficient is constant along this equilibrium. Solving for one unit of time multiplies each such variation by $e^{HS(v)}>1$. Earlier rows have zero derivative in the last input. For a matrix with two diagonal blocks, a zero block above the diagonal splits its characteristic determinant into the product of those of the diagonal blocks. Thus all $m-1$ multipliers count in the full prefix, even if other coordinates depend on them.

The time-one map here acts on the entire prefix and does not depend on the choice of its limiting direction. Select countably many of the neighborhoods covering the possible limits. This works since balls with rational centers and radii form a countable base in each coordinate patch. For each such ball contained in a covering neighborhood choose one containing neighborhood. Every convergent prefix eventually stays in one of them. Pull the corresponding graph back by $j$ inverse steps for every integer $j\ge0$. Each inverse is Lipschitz on smaller patches by the derivative bound. Appending later tokens as free coordinates gives at most
$$
i(d-1)-(m-1)+(n-i)(d-1)=n(d-1)-(m-1)
$$
parameters. Taking countable unions and including the first-token exception proves the upper bound.

## Attaining the bound and testing the hypotheses

**Sources** · [Paper, sharpness and necessity](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L718-L757) · [Teschl, linearization and variation of constants](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) · [Axler, invariant subspaces](https://linear.axler.net/LADR4e.pdf)

First suppose $\lambda>0$, now allowing $m=1$ as well. Choose $A=kI$, $k>0$, and let $E$ be the lower space, $B=V|_E$ the action of $V$ on it, $C=B-\lambda I$. Start with $x_1=N(\xi+r_1)$ and $x_2=N(-\xi+r_2)$ for small $r_1,r_2\in E$. Their leading parts remain on the line of $\xi$ because the first two projected pulls are linear combinations on that line. At $r_1=r_2=0$ the two scores in row two are $-k,k$. Thus
$$
p=\frac{e^{-k}}{e^{-k}+e^k}=\frac1{1+e^{2k}},\qquad q=1-p,\qquad p/q=e^{-2k}.
$$
The pull there is $\lambda(p-q)\xi$, so its dot product with $-\xi$ is $\lambda(q-p)$. At zero the lower components vanish. Differentiating their equations kills derivatives of scalar coefficients multiplying those components. The coordinates $r_j$ divide by a length equal to one there, with numerator zero. Thus the diagonal derivatives are
$$
B-\lambda I=C,\qquad qB-\lambda(q-p)I=q(B-\lambda I)+p\lambda I=qC+p\lambda I .
$$
Why look at the derivative for one unit of time? At a stationary point the equation for an infinitesimal displacement $h$ is $\dot h=Mh$, with $M$ the derivative of the velocity. A displacement along an eigenvector with eigenvalue $\mu$ evolves by $e^{\mu t}$. For a complex eigenvalue $a+ib$, the exponential is $e^{at}(\cos(bt)+i\sin(bt))$. Its length multiplier at time one is $e^a$ because the coordinates cosine and sine on the unit circle have squared sum one. In a chain, links lie above the diagonal, so each power of the matrix has the corresponding powers on the diagonal. Summing the exponential series gives the same multipliers there.

If the largest real part of an eigenvalue of $C$ is $-g<0$, choose $k$ with $e^{-2k}\lambda<g$. The second block has largest real part $-qg+p\lambda=q(-g+e^{-2k}\lambda)<0$. Both blocks therefore have time-one multipliers of modulus below one. The same chain scaling makes the derivative norm less than one. Continuity keeps the norm below some $c<1$ on a small ball and nearby choices of $\xi$. Distance to zero is at most $c^j$ times its initial value after $j$ steps. Continuity of the flow for the intervening fractions of a step gives convergence throughout. If $E$ is zero, the pairs are already stationary.

Recover $\xi=N(Px_1)$ and $r_j=(I-P)x_j/\|Px_j\|$ by cancelling the common normalization. This smooth inverse proves that the family really has dimension
$$
\begin{aligned}
(m-1)+2(d-m)+(n-2)(d-1)
 &=m-1+2d-2m+nd-n-2d+2\\
 &=n(d-1)-(m-1).
\end{aligned}
$$
Its two limits are opposite. If $m=1$, each choice of leading sign is open away from zero and these parameters describe an open family of failures.

If $\lambda\le0$, instead take $u_2(0)<0$ with $Px_1(0)\ne0$. The first direction has $u_1(t)>0$ for finite times and tends to $\xi$. Put $B_0(t)=\int_0^t(\lambda p_{22}-\alpha_2)\,dr$, with $\alpha_i=\langle x_i,h_i\rangle$. Multiplying the second scalar equation by $e^{-B_0}$ and integrating gives
$$
u_2(t)=e^{B_0(t)}\left[u_2(0)+\int_0^t e^{-B_0(r)}\lambda p_{21}(r)u_1(r)\,dr\right]<0.
$$
The bracket starts negative and adds a nonpositive integral. Its sign prevents convergence to a direction with leading coordinate one. These strict initial conditions have positive probability. This proves necessity when we demand almost-sure consensus for every score matrix. For $\lambda>0$ and $m=1$, the argument needed just one choice of $A$ to disprove that universal property. Sufficiency follows from Theorem 1.

---

[All chapters](README.md) · [Previous](07-deepmind.md) · [Next](09-spacing.md) · [Printable guide](consensus-guide.pdf)
