[All chapters](README.md) · [Previous](09-spacing.md) · [Printable guide](consensus-guide.pdf)

# When the lower coordinates rotate

## What the extra assumption buys

**Sources** · [Paper, Theorem 8](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L1027-L1069) · [Axler, Chapters 5 and 8](https://linear.axler.net/LADR4e.pdf) · [Symmetric polynomials](https://mathworld.wolfram.com/FundamentalTheoremofSymmetricFunctions.html) · [Mityagin, zero sets](https://arxiv.org/abs/1512.07276) · [Yi, assumption (H)](https://arxiv.org/pdf/2611.39030#page=10)

**Theorem 8, mathematical proof.** Allow $V$ to be nonsymmetric. Assume its leading eigenvalue $\lambda$ is real and **semisimple**, meaning that the Jordan chains for it have length one. All other eigenvalues have smaller real part. Let $L$ be the leading space and $E$ the sum of the remaining real Jordan blocks. Every $x$ has a unique expression $l+y$ with $l\in L$, $y\in E$. Define $Px=l$. This projection can be **oblique**, meaning $E$ need not be perpendicular to $L$. Keep $B=V|_E$ and $C=B-\lambda I$. As before assume $\lambda>0$ and $m=\dim L\ge2$ for the forward conclusion.

For a complex number $r+i\omega$, $r$ is its real part and $\omega$ its imaginary part. In real Jordan coordinates the linear flow $e^{sB}$ on a conjugate eigenvalue pair rotates through angle $\omega s$ and scales by $e^{rs}$. Longer chains also contribute polynomial factors, as shown below. Angles are in radians, with one full turn $2\pi$. For each fixed $r$ require one $T_r>0$ such that $\omega T_r$ is an integer multiple of $2\pi$ for every frequency in that group. Distinct groups can use different periods. Real eigenvalues have $\omega=0$. One conjugate pair needs just $2\pi/|\omega|$, so a lower space of dimension at most three always qualifies.

We use the uniform version of the original strict bound for nonzero vectors. On the compact unit sphere in the complement, the continuous positive difference $\lambda-\langle By,y\rangle$ has a positive minimum $\delta$. Rescaling a nonzero vector by its length yields the bound below. If the complement is zero there is nothing to check. Under this bound $\langle By,y\rangle\le(\lambda-\delta)\|y\|^2$, put $B(u+iv)=(r+i\omega)(u+iv)$. Then $Bu=ru-\omega v$ and $Bv=rv+\omega u$. Adding the two inner products cancels the mixed terms, giving
$$
r(\|u\|^2+\|v\|^2)=\langle Bu,u\rangle+\langle Bv,v\rangle
 \le(\lambda-\delta)(\|u\|^2+\|v\|^2).
$$
The sum of squares is positive, so $r\le\lambda-\delta$. Thus the original splitting has the required gap, and $d\le5$ implies $d-m\le3$.

There is also a statement about varying the lower matrix. Failure of the period condition requires two conjugate pairs with the same sum $2r$. For the indexed characteristic roots, form every sum of two different indices, then multiply the squared differences over all pairs of distinct index pairs. A coincident sum makes this product zero. Permuting roots just reorders factors, with signs removed by the squares. The fundamental theorem of symmetric polynomials expresses the product as a polynomial in the elementary symmetric sums, the sums of products of distinct roots of each prescribed length. These are signed coefficients of the characteristic polynomial, hence polynomial in the entries. Distinct powers of three have distinct two-term sums by base-three digits. Thus the polynomial is nonzero somewhere. Its zero set has volume zero. This statement concerns varying matrices. The conjecture requires a conclusion for each fixed matrix.

## Changing the clock without losing a tail of the path

**Sources** · [Paper, rescaling and conditional limit](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L1071-L1116) · [Teschl, linear differential equations](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) · [Capture, Yi, Lemma B.1](https://arxiv.org/pdf/2611.39030#page=15)

For $Px_1(0)\ne0$ take $\xi=N(Px_1(0))$. Write $u_i=\langle\xi,Px_i\rangle$, $z_i=Px_i-u_i\xi$ and $y_i=(I-P)x_i$. Projection of the row works as before because $PV=VP=\lambda P$. Differentiation of $N(e^{tV}x_1(0))$ by the rule in Chapter 9 gives the first row. Cancelling $e^{\lambda t}$ gives $N(Px_1(0)+e^{tC}y_1(0))$, so the lower term decays exponentially by the strict gap. The sign argument still uses $\dot u_i=(\lambda q-\alpha_i)u_i+H$, $q=p_{ii}$ and $H=\lambda\sum_{j<i}p_{ij}u_j$. For an exponentially converging prefix, $H\ge h>0$ eventually by the uniform weight bound.

On the positive side, $0<\epsilon\le u_i\le\|P\|$. Set $\Gamma=H/u_i\ge h/\|P\|$. Dividing the lower equation by $u_i$ cancels $\alpha_i$, giving $\dot Y_i=(qC-\Gamma I)Y_i+\sum_{j<i}p_{ij}By_j/u_i$. The two matrix terms commute. From $r$ to $t$ their multiplier is $e^{C\int_r^t q}e^{-\int_r^t\Gamma}$, bounded by $K e^{-(t-r)h/\|P\|}$. In the $Z_i$ equation the $C$ term is absent. The forcing decays exponentially by the prefix assumption. The integral evaluated in Chapter 9 gives exponential decay, including the equal-rate case after reducing the exponent.

On the opposite side put $\ell=-u_i\ge\epsilon$, $w=z_i/\ell$, $v=y_i/\ell$. Change the time of the **whole prefix** by $s=\int_0^t q(r)\,dr$. Scores lie between $-\|A\|$ and $\|A\|$, so $q\ge e^{-\|A\|}/(i e^{\|A\|})=:q_0>0$ and $q_0t\le s\le t$. Thus the two clocks both run forever and preserve exponential bounds. Write a prime for $(1/q)d/dt$. Subtracting $w\dot\ell/\ell$ or $v\dot\ell/\ell$ cancels the radial term and gives
$$
\begin{aligned}
w'&=aw+f,& f&=\frac{\lambda}{q\ell}\sum_{j<i}p_{ij}z_j,\\
v'&=(C+aI)v+g,&g&=\frac1{q\ell}\sum_{j<i}p_{ij}By_j,\qquad a=\frac H{q\ell}.
\end{aligned}
$$
Now $a\ge h/\|P\|=:c>0$, all ratios are bounded, and $f,g=O(e^{-\gamma s})$ for some $\gamma>0$. Multiply the first equation by $\exp(-\int_s^r a)$ at time $r$ and integrate forward. The endpoint term tends to zero because $w$ is bounded and the multiplier is at most $e^{-c(r-s)}$. Thus
$$
w(s)=-\int_s^\infty e^{-\int_s^r a} f(r)\,dr,\qquad
\|w(s)\|\le K e^{-\gamma s}\int_0^\infty e^{-(c+\gamma)t}\,dt
=\frac{K e^{-\gamma s}}{c+\gamma}.
$$
Along any late sequence with $v\to0$, $x_i=N(-\xi+w+v)\to-\xi$ and $\ell\to1$. Cancelling the attention denominator gives $p_{ij}/q=\exp(x_i^\top A(x_j-x_i))\to\exp(-2\xi^\top A\xi)$ for $j<i$. Consequently $a\to a_0=\lambda(i-1)\exp(-2\xi^\top A\xi)$ **along such sequences**. We have yet to show whether $v$ tends to zero.

## Selecting one real part without dividing by zero

**Sources** · [Paper, extra coordinate and cuts](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L1118-L1181) · [Axler, Jordan form](https://linear.axler.net/LADR4e.pdf) · [Cauchy–Schwarz](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/InnerProductSpace/Basic.lean#L446)

If $E$ is zero take $v=0$. Otherwise group the real Jordan coordinates of $C$ by real part $\rho_j$. In these coordinates $C_j=\rho_j I+S_j+N_j$, with $S_j^\top=-S_j$ giving planar rotations and $N_j$ the links of the chain. The links commute with the rotations and are **nilpotent**, so some power is zero. Measure lengths in these coordinates until we change back. Fixed invertible linear changes bound the old and new norms by constant multiples of one another.

Choose $0<\eta<\gamma$ avoiding the finitely many coincidences $-a_0-\eta=\rho_j$. Include a new entry $v_*=e^{-\eta s}$ with $\rho_*=-a_0-\eta$. Let $d_0$ be the minimum spacing between distinct real parts including this one. Scale chains as in Chapter 8 so $\|N_j\|<d_0/8$. Define
$$
b_j=a+\rho_j+\frac{\langle v_j,N_jv_j\rangle}{\|v_j\|^2},
\qquad b_*=-\eta ,
$$
setting the quotient to zero at zero. Since $\langle v_j,S_jv_j\rangle=-\langle S_jv_j,v_j\rangle=0$, the squared length $d_j=\|v_j\|^2$ satisfies $d_j'=2b_jd_j+2\langle v_j,g_j\rangle$. This holds also for the extra entry with $g_*=0$.

Put $D=\sum d_j\ge e^{-2\eta s}$ and $M_j=d_j/D$. Cut the ordered list into a nonempty higher group $H_+$ and lower group $H_-$. For $U=\sum_{j\in H_+}M_j$, the quotient rule gives
$$
\begin{aligned}
U'&=\frac{\sum_{j\in H_+}d_j'}{D}-U\frac{\sum_k d_k'}{D}\\
 &=2\sum_{j\in H_+}M_j b_j-2\sum_{j\in H_+,\,k}M_jM_k b_k+\mathcal R\\
 &=2\sum_{j\in H_+,\,k\in H_-}M_jM_k(b_j-b_k)+\mathcal R .
\end{aligned}
$$
The last equality inserts $\sum_k M_k=1$ in the first sum and cancels pairs within $H_+$ by swapping indices. Each forcing numerator is bounded by $2\sqrt D\|g\|$ by Cauchy–Schwarz, so $|\mathcal R|\le4\|g\|/\sqrt D=O(e^{-(\gamma-\eta)s})$.

Across the cut ordinary entries satisfy $b_j-b_k\ge d_0-2d_0/8=3d_0/4$. For the extra entry $b_*=a+\rho_*+(a_0-a)$. For sufficiently late times and $\|v\|\le r_0$ with $r_0$ sufficiently small, $|a_0-a|<d_0/4$ by the conditional limit. Otherwise a contradicting sequence with $s\ge k$ and $\|v\|\le1/k$ would exist. When $\|v\|>r_0$, the contribution involving $M_*$ is bounded by a constant times $e^{-2\eta s}/r_0^2$. Thus for some $c,\sigma,K>0$,
$$
U'\ge c U(1-U)-K e^{-\sigma s},\qquad
\sum_{j\in H_+,\,k\in H_-} M_jM_k=U(1-U).
$$
Since $(-K e^{-\sigma s}/\sigma)^\prime=K e^{-\sigma s}$, the derivative of $U-Ke^{-\sigma s}/\sigma$ is at least $cU(1-U)\ge0$. This bounded increasing function has a limit, hence so does $U$. An interior limit would force $U'$ eventually above a positive constant, impossible. Each cut therefore tends to zero or one. From the empty upper set to the whole list these nested sums jump once from zero to one in the limit. Their successive differences are the individual masses, so exactly one tends to one.

## Undoing the rotations

**Sources** · [Paper, limiting direction](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L1183-L1202) · [Matrix exponentials and Jordan chains](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) · [Normalization estimates](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Normed/Group/Basic.lean#L544-L550)

If $M_*\to1$ then $\|v\|^2=e^{-2\eta s}(1-M_*)/M_*\to0$. Otherwise the winning group $j$ eventually has $M_j\ge1/2$, and $\|v_j\|\ge\sqrt{D/2}\ge e^{-\eta s}/2$. Write $J=S_j+N_j$ and $h=e^{-sJ}v_j$. Differentiation gives
$$
h'=-Jh+e^{-sJ}[(a+\rho_j)v_j+Jv_j+g_j]=(a+\rho_j)h+e^{-sJ}g_j.
$$
Normalization kills the parallel first term. By Chapter 9, $\|DN_h\|\le1/\|h\|$. Since $\|v_j\|\le\|e^{sJ}\|\|h\|$,
$$
\|(N(h))'\|\le \frac{\|e^{-sJ}\|\|e^{sJ}\|\|g_j\|}{\|v_j\|}.
$$
Both matrix norms grow at most polynomially. Indeed $e^{sJ}=e^{sS_j}\sum_{\ell=0}^{k}s^\ell N_j^\ell/\ell!$ if $N_j^{k+1}=0$, and the first factor preserves length. Thus the derivative is bounded by a polynomial times $e^{-(\gamma-\eta)s}$. Integrating the tail gives exponential convergence to a unit $h_\infty$.

For nonzero $a,b$, inserting $b/\|a\|$ and using $|\|a\|-\|b\||\le\|a-b\|$ gives $\|N(a)-N(b)\|\le2\|a-b\|/\|a\|$. Applying this after multiplying unit vectors by $e^{sJ}$ costs at most $2\|e^{sJ}\|\|e^{-sJ}\|$. This polynomial factor preserves exponential smallness. For the greatest $\ell$ with $N_j^\ell h_\infty\ne0$, divide the polynomial by $s^\ell/\ell!$. Only $N_j^\ell h_\infty$ survives. Its unit direction $e_0$ satisfies $N_je_0=0$. All other groups have vanishing relative length. Therefore $N(v(s))=e^{sS_j}e_0+o(1)$ in the chosen coordinates.

For $r=\lambda+\rho_j$ take $T=T_r$. The rotation at $T$ is the identity. At times $kT$ the direction converges. Changing back and normalizing gives a unit vector $e\in E$ with $e^{TC}e=e^{\rho_jT}e$, since the links kill $e_0$ and the rotations have returned.

## Sampling one period at a time

**Sources** · [Paper, return map](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L1204-L1248) · [Carrillo, analytic flows](https://doi.org/10.5802/crmath.271) · [Isolated zeros](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Analytic/IsolatedZeros.lean#L220-L228) · [Intermediate values](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Topology/Order/IntermediateValue.lean#L527-L540) · [Trigonometry](https://openstax.org/books/calculus-volume-1/pages/1-3-trigonometric-functions)

If $v\to0$ the prefix tends to the equilibrium ending at $-\xi$ and we use $T=1$. Otherwise fix the preceding tokens at $\xi$ and draw
$$
X(\theta)=N(-\xi\cos\theta+e\sin\theta),\qquad 0\le\theta\le\pi .
$$
Cosine and sine are the two coordinates on the unit circle at angle $\theta$. For $\theta_k=\arctan\|v(kT)\|$, the angle whose tangent is that length in $[0,\pi/2)$, division by $\cos\theta_k>0$ gives $X(\theta_k)=N(-\xi+e\|v(kT)\|)$. Bounded $v$ keeps these angles away from $\pi/2$. Since $w\to0$ and $N(v(kT))\to e$, the actual sampled prefixes approach their corresponding points on the arc.

With the earlier tokens fixed, $z_i=0$ persists and $y_i'=(B-\alpha_i I/q)y_i$. After time $T$, $e^{TB}e=e^{\lambda T}e^{TC}e=e^{rT}e$ and the remaining scalar multiplier is positive. Thus the map advancing a prefix by $T$ sends this arc into itself. It fixes both endpoints. Uniqueness in both time directions gives injectivity. A continuous injection of an interval fixing its endpoints increases strictly and takes every intermediate value. Call its angular map $F$.

The two vectors $\xi,e$ are linearly independent. In their coordinates the inverse angle is locally obtained by a ratio and an inverse trigonometric function, choosing a nonzero denominator. Both the arc and its local inverse are real analytic up to the endpoints. The vector field is analytic since the attention denominators and $q$ stay positive. Analytic dependence of its solutions on initial data makes $F$ analytic. At $\theta=\pi/2$ the leading coordinate $u_i$ vanishes with positive derivative $H/q$. It cannot cross back, so $F(\pi/2)>\pi/2$. Thus $F(\theta)-\theta$ is not identically zero. Infinitely many zeros on this compact interval would have an accumulation point, contradicting the analytic identity theorem.

Write $Y_k$ for the actual prefix and $Y(\theta)$ for the ideal one. Uniform continuity of the time-$T$ map $\Phi_T$ gives
$$
\begin{aligned}
\|Y(\theta_{k+1})-Y(F(\theta_k))\|
 &\le\|Y(\theta_{k+1})-Y_{k+1}\|\\
 &\quad+\|\Phi_T(Y_k)-\Phi_T(Y(\theta_k))\|\to0 .
\end{aligned}
$$
Continuity of the inverse on the compact arc gives $\theta_{k+1}=F(\theta_k)+o(1)$. Between two distinct lower and upper limits choose a nonfixed $c$. If $F(c)>c$, errors below $(F(c)-c)/2$ force every late step starting above $c$ to end above $c$. If $F(c)<c$, the reverse trap holds below $c$. Both contradict repeated visits to each side. The angles converge, and taking limits gives a fixed point.

## Why this proves almost-sure consensus and where it stops

**Sources** · [Paper, expansion over one period](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L1250-L1272) · [Examples in Appendix A](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L1274-L1319) · [Local graph bound](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L655-L685) · [Yi, Theorem 6.4](https://arxiv.org/pdf/2611.39030#page=12)

The limiting sampled point repeats after $T$. If $v\to0$, this is the equilibrium at $-\xi$ with $T=1$. Otherwise the bound on $\theta_k$ puts its limiting angle strictly below $\pi/2$, so $u_i=-\cos\theta/\|-\xi\cos\theta+e\sin\theta\|<0$. Its leading coordinate is negative and cannot cross zero and return. With the earlier tokens fixed, $f=0$ and $w=0$ on this orbit, so varying $w$ gives $\delta w'=a\,\delta w+(\delta a)0$. The one-period multiplier is $\exp(\int_0^T a\,ds)>1$ in each of $m-1$ directions. Differentiating the factor $1/q$ in an earlier row gives zero times its derivative because that row's velocity is zero. Thus the derivative still has the triangular structure from Chapter 8. For each prefix the proof uses only the finite list of sampling times $1$ and the chosen $T_r$, one per lower real part. These time maps act on the whole prefix and are independent of its limiting direction. Apply the graph bound separately to each time map and take the union.

Chapter 8's pairs and inverse use only the invariant splitting and the negative real parts in $C$. Its necessity argument uses only the sign equation. The earlier dimension count for $Px_1(0)=0$ holds because $P$ has rank $m$. In Chapter 9 the map $x_2(0)\mapsto z_2(0)$ still has image $W$ since it fixes every element of $W$. Each lower eigenvalue $\mu$ has $\operatorname{Re}(\mu)/i-\lambda<-\lambda/2$ for $i\ge2$. Thus Chapter 9 still applies with $u_i=\langle\xi,Px_i\rangle$ and $\Delta=\lambda-\max\operatorname{Re}\operatorname{spec}B$. The linear map $DN_\xi$ kills exactly the line of $\xi$, which intersects $E$ only at zero. On the compact unit sphere of $E$ its output length therefore has a positive minimum if $E\ne0$. Jordan chains can put polynomial factors in the bounds on the slowest group. For data with a nonzero component in that group, applying the exponential formula also to its inverse bounds that group's norm below by a positive constant times $e^{-\Delta t}/(1+t)^k$ for some $k$. Taking logarithms adds at most a constant times $\log(1+t)/t\to0$ to the rate error.

**Sources** · [Paper, worked matrices](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L1274-L1319) · [Axler, invariant subspaces](https://linear.axler.net/) · [Yi, Theorem 6.4](https://arxiv.org/pdf/2611.39030#page=12) · [Orbit check](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/c5c19be3cec19a9469bfcab51c123ac9d4563587/experiments/check_attention.py#L102-L118) · [Sampled error](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/c5c19be3cec19a9469bfcab51c123ac9d4563587/experiments/results.txt#L75-L77)

The first two examples in the paper test **which** projection and **which** gap are needed. For the map $V(a,b,c)=(a-c/2,b,c/2)$, the vectors $e_1,e_2$ are fixed. On $e_1+e_3$ we get $(1-1/2,0,1/2)=(e_1+e_3)/2$. Therefore
$$
(a,b,c)=(a-c,b,0)+c(1,0,1),\qquad P(a,b,c)=(a-c,b,0).
$$
The second term is in $E$. In the first-token formula it gets multiplied by $e^{(1/2-1)t}=e^{-t/2}$. The normalized limit uses $(a-c,b,0)$ whenever this is nonzero. Orthogonal projection would have given $(a,b,0)$.

For the other example let the leading value be one and let the lower action be $B(x,y)=(3y,0)$. At $v=(1,1)/\sqrt2$ we have $\langle Bv,v\rangle=(3/\sqrt2)(1/\sqrt2)+0=3/2>1$. Yet $B^2(x,y)=B(3y,0)=(0,0)$, so $e^{t(B-I)}=e^{-t}(I+tB)$ tends to zero. This illustrates the difference between the two gap conditions.

For a concrete obstruction take $V=I_2\oplus(-I_4+\Omega)$, meaning two independent diagonal blocks, with $\Omega=J\oplus\sqrt2 J$ and $J(a,b)=(-b,a)$. With two tokens and $A=0$, weights in the second row are both $1/2$. Set $x_1=e_1$ and $x_2=-e_1/2+z$, $z=e^{t\Omega/2}y$ with $\|y\|=\sqrt3/2$ in the lower space. Then $\|x_2\|^2=1/4+3/4=1$. Since $\langle z,\Omega z\rangle=0$,
$$
\begin{aligned}
h_2&=(x_1+Vx_2)/2=e_1/4-z/2+\Omega z/2,\\
\alpha_2&=-1/8-\|z\|^2/2=-1/8-3/8=-1/2,\\
h_2-\alpha_2 x_2&=e_1/4-z/2+\Omega z/2-e_1/4+z/2=\Omega z/2=\dot x_2 .
\end{aligned}
$$
If both planar components are nonzero a period would make both angles whole turns, so their ratio $\sqrt2$ would be rational. A reduced fraction $a/b=\sqrt2$ implies $a^2=2b^2$, making $a$ even. Substituting $a=2k$ gives $b^2=2k^2$, making $b$ even too, a contradiction. This exceptional path defeats the common-period argument. The example alone says nothing about a positive-measure set of starts. Here $n=m=2$, so Yi's theorem still gives consensus almost surely.

---

[All chapters](README.md) · [Previous](09-spacing.md) · [Printable guide](consensus-guide.pdf)
