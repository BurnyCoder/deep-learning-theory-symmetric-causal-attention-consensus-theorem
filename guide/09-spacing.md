[All chapters](README.md) · [Previous](08-dimension.md) · [Next](10-periods.md) · [Printable guide](consensus-guide.pdf)

# How fast do two tokens come together?

## Subtracting the motion they share

**Sources** · [Paper, ratio equations](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L759-L780) · [Earlier rate bounds, Yi, Proposition 6.6](https://arxiv.org/pdf/2611.39030#page=12) · [Quotient rule](https://openstax.org/books/calculus-volume-1/pages/3-3-differentiation-rules)

**Theorem 3, mathematical proof.** Assume the hypotheses of Theorem 1, $n\ge2$ and $Px_1(0)\ne0$. Take a path on which every token approaches $\xi$ exponentially. Chapter 8 shows that this occurs almost surely. Let $t$ be the original time. We want the first nonzero term of $x_i(t)-x_j(t)$, including its direction. All $u_i=\langle x_i,\xi\rangle$ are eventually positive. Write
$$
x_i=u_i\xi+z_i+y_i,\quad z_i\in W=L\cap\xi^\perp,\quad y_i\in E=L^\perp .
$$
Divide by $u_i$ to define $Z_i=z_i/u_i$ and $Y_i=y_i/u_i$. Put $D_i=Y_i-Y_1$, $c_{ij}=p_{ij}u_j/u_i$ and $s_i=\sum_{j\le i}c_{ij}$. Recall $B=V|_E$ and $C=B-\lambda I$. With $\alpha_i=\langle x_i,h_i\rangle$, the row equations give
$$
\begin{aligned}
\dot u_i/u_i&=\lambda s_i-\alpha_i,\\
\dot Z_i&=\dot z_i/u_i-Z_i\dot u_i/u_i\\
 &=\lambda\sum_{j\le i} c_{ij}Z_j-\alpha_i Z_i-Z_i(\lambda s_i-\alpha_i)
 =\lambda\sum_{j\le i}c_{ij}(Z_j-Z_i),\\
\dot Y_i&=\sum_{j\le i}c_{ij}BY_j-\alpha_iY_i-Y_i(\lambda s_i-\alpha_i)
 =\sum_{j\le i}c_{ij}BY_j-\lambda s_iY_i .
\end{aligned}
$$
In the first row $c_{11}=1$, $Z_1=0$ and $\dot Y_1=CY_1$. Thus
$$
\begin{aligned}
\dot D_i
 &=\sum_{j\le i}c_{ij}B(D_j+Y_1)-\lambda s_i(D_i+Y_1)-CY_1\\
 &=\sum_{j\le i}c_{ij}BD_j-\lambda s_iD_i+(s_iB-\lambda s_iI-C)Y_1\\
 &=\sum_{j\le i}c_{ij}BD_j-\lambda s_iD_i+(s_i-1)CY_1 .
\end{aligned}
$$
This removes the first token's drift even if that drift decays very slowly.

## Bounding the errors in averaging

**Sources** · [Paper, bounds for the two systems](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L782-L797) · [Teschl, Lemma 2.7 and linear systems](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) · [Mean value inequality](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Calculus/MeanValue.lean#L442)

**Sources** · [OpenStax, exponentials and logarithms](https://openstax.org/books/calculus-volume-1/pages/1-5-exponential-and-logarithmic-functions) · [Logarithm identities](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean#L125-L146) · [Derivative of the logarithm](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean#L47)

We need two more rules for exponentials. The **natural logarithm** $\log x$ of $x>0$ is the number $y$ with $e^y=x$. Exponentials increase strictly, so logarithms preserve strict inequalities. For $x=e^a$ and $y=e^b$, $x/y=e^{a-b}$ gives $\log(x/y)=a-b=\log x-\log y$. Differentiating $e^{\log x}=x$ gives $e^{\log x}(\log x)'=1$, hence $(\log x)'=1/x$. For positive $J(t)$, the chain rule therefore gives $(\log J)'=J'/J$. We also write $k!=1\cdot2\cdots k$, pronounced “$k$ factorial”, with $0!=1$.

For positive $g$, $f=O(g)$ means $\|f(t)\|\le K g(t)$ eventually for some constant $K$. Write $f=o(g)$ if $\|f(t)\|/g(t)\to0$. Put $R=\max_i(\|Z_i\|+\|D_i\|)$ and $\nu=\lambda/2$. Since $u_i$ stays away from zero, $R+\|Y_1\|=O(e^{-\epsilon t})$ for some $\epsilon>0$. By normalization $x_i=N(\xi+Y_1+D_i+Z_i)$. At $R=0$ all inputs agree for any fixed small $Y_1$, so $c_{ij}=1/i$. The derivatives are bounded in a closed small neighborhood. Varying just $D,Z$ therefore gives $c_{ij}-1/i=O(R)$ and $s_i-1=\sum_{j\le i}(c_{ij}-1/i)=O(R)$.

Replace $c_{ij}$ by $1/i$ and $s_i$ by one. In the first system each coefficient error multiplies $Z_j-Z_i$, of size at most $2R$. In the second it multiplies $BD_j$, $\lambda D_i$ or $CY_1$. With finitely many terms the errors are respectively $O(R^2)$ and $O(R^2+R\|Y_1\|)=O(e^{-\epsilon t}R)$.

The remaining linear equations depend only on the current and earlier indices. For $i\ge2$ their diagonal parts are $\lambda/i-\lambda$ and $B/i-\lambda I$. The first rates are distinct for each coordinate and at most $-\nu$. For a lower eigenvalue $\mu<\lambda$ we have $\mu/i-\lambda\le\mu/2-\lambda<-\nu$ when $\mu\ge0$, and $\mu/i-\lambda<-\lambda$ otherwise. A constant linear equation $\dot x=Mx$ advances by the matrix exponential $e^{Mt}=\sum_{k\ge0}t^kM^k/k!$, as one sees by differentiating the series. In a linked Jordan chain this gives a polynomial times an exponential and possibly a rotation. Any polynomial times $e^{-ct}$ tends to zero for $c>0$, since the series for $e^{ct}$ contains a positive term of one degree higher. The strict gap therefore gives a bound $K e^{-(\nu+\delta)t}$ for the second system with some $\delta>0$. Distinct rates in the first system give independent eigenvectors and the bound $K e^{-\nu t}$.

For $\dot x=Mx+f$ the product rule gives $(e^{-Mt}x)'=e^{-Mt}f$. Integrate from $t_0$ to $t$ and multiply by $e^{Mt}$. Each forcing term at $r$ advances by $e^{M(t-r)}$. Applying the bounds to both systems and absorbing initial terms into $K$ gives
$$
\begin{aligned}
R(t)&\le K e^{-\nu t}+K\int_{t_0}^t e^{-\nu(t-r)} e^{-\epsilon r}R(r)\,dr,\\
U(t):=e^{\nu t}R(t)&\le K+K\int_{t_0}^t e^{-\epsilon r}U(r)\,dr=:J(t).
\end{aligned}
$$
Here $J\ge K>0$, so $J'/J=K e^{-\epsilon t}U/J\le K e^{-\epsilon t}$. Integrating gives $\log(J(t)/K)\le K(e^{-\epsilon t_0}-e^{-\epsilon t})/\epsilon$. Thus $U$ is bounded. In the second system $e^{\nu t}D_i$ has a decaying initial term and an error bounded by a constant times
$$
\begin{aligned}
\int_{t_0}^t e^{-\delta(t-r)}e^{-\epsilon r}\,dr
 &=e^{-\delta t}\int_{t_0}^t e^{(\delta-\epsilon)r}\,dr\\
 &=\begin{cases}
 (e^{-\epsilon t}-e^{-\delta(t-t_0)-\epsilon t_0})/(\delta-\epsilon)&\delta\ne\epsilon,\\
 (t-t_0)e^{-\delta t}&\delta=\epsilon .
 \end{cases}
\end{aligned}
$$
Both expressions go to zero. We have $R=O(e^{-\nu t})$ and $D_i=o(e^{-\nu t})$. If $E$ is zero, the entire second system is absent.

## Why the leading vector is multiplied by the row number minus one

**Sources** · [Paper, mode coefficients](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L799-L830) · [Ross, equation (3.6)](https://arxiv.org/pdf/2210.08091#page=8) · [Proper linear subspaces have zero volume](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L171)

A **mode** is a pattern of coefficients across the list that averaging multiplies by a single number. Let $M$ now denote prefix averaging, $(Mz)_i=(z_1+\cdots+z_i)/i$. The binomial coefficient $\binom ab$ counts ways to select $b$ objects from $a$, zero for $b>a$. For $b\le a$ it is $a!/(b!(a-b)!)$, where $a!=1\cdot2\cdots a$ and $0!=1$. Set $p_i^{(k)}=\binom{i-1}{k-1}$. These are vectors on token indices, unrelated to the attention weights $p_{ij}$. This is the finite version of the columns in Ross, equation (3.6), numbered from one here. Multiplying an eigenvector by $-1$ leaves its eigenvalue unchanged, so we drop the alternating column signs. Classify choices of $k$ indices from $1,\ldots,i$ by their largest index $j$. For $i\ge k$ this gives
$$
(Mp^{(k)})_i
 =\frac1i\sum_{j=1}^i\binom{j-1}{k-1}
 =\frac1i\binom ik
 =\frac{(i-1)!}{k(k-1)!(i-k)!}
 =\frac1k p_i^{(k)} .
$$
For $i<k$ both sides vanish. Each column starts with zeros then a one at $i=k$, so we can solve for the coefficients successively. On lists with $Z_1=0$, write $Z_i=\sum_{k=2}^i p_i^{(k)}a_k$. Each $a_k$ is a vector in $W$. The equation is $\dot Z=\lambda(M-I)Z+O(R^2)$. Applying the fixed inverse change of coordinates gives
$$
\dot a_k=-\sigma_k a_k+O(e^{-\lambda t}),\qquad \sigma_k=\lambda(1-1/k),
$$
because $2\nu=\lambda$. Thus $(e^{\sigma_k t}a_k)'=O(e^{-(\lambda-\sigma_k)t})$. The integral of this bound after $t$ is a constant times $e^{-(\lambda-\sigma_k)t}/(\lambda-\sigma_k)$, finite since $\lambda-\sigma_k=\lambda/k>0$. Calling the limit $b_k$ and multiplying back yields $a_k=b_ke^{-\sigma_k t}+O(e^{-\lambda t})$.

Only $k=2$ survives multiplication by $e^{\nu t}$, and $p_i^{(2)}=\binom{i-1}1=i-1$. With $b=b_2$, the second row has $a_2=Z_2=z_2/u_2$ eventually. Even before $u_2$ is positive, $\dot z_2=(\lambda p_{22}-\alpha_2)z_2$ since $z_1=0$. Solve this scalar multiplication equation, use $u_2\to1$, and obtain
$$
b=\lim_{t\to\infty}\frac{e^{\nu t}z_2(t)}{u_2(t)}
 =\exp\left(\int_0^\infty(\lambda p_{22}-\alpha_2+\nu)\,dr\right)z_2(0).
$$
The limiting integrand is $\lambda/2-\lambda+\lambda/2=0$. Smoothness and exponential convergence make its absolute value integrable. The multiplier is positive. For a fixed first token with nonzero leading projection, the kernel of projection, the set of vectors sent to zero by projection onto the $(m-1)$-dimensional $W$, is a proper subspace. Its sphere section is null by the cone calculation of Chapter 6. Integrating over the first token gives $b\ne0$ almost surely.

## Recovering the actual sphere distances

**Sources** · [Paper, spacing and the logarithmic rate](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/3b96618c0a0e7231b3d3812f0a4a29ab3d081660/paper/causal-attention.tex#L832-L849) · [Taylor remainder along a segment](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Calculus/Taylor.lean#L382) · [Axler, spectral theorem](https://linear.axler.net/LADR4e.pdf) · [Simulated rates](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/c5c19be3cec19a9469bfcab51c123ac9d4563587/experiments/results.txt) · [Table calculations](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/c5c19be3cec19a9469bfcab51c123ac9d4563587/experiments/crosscheck.py#L84-L113)

Differentiating $N(v)=v/\|v\|$ in a direction $h$ gives
$$
DN_v(h)=\frac{h}{\|v\|}-\frac{v\langle v,h\rangle}{\|v\|^3},\qquad
DN_\xi(h)=h-\xi\langle\xi,h\rangle .
$$
Indeed, the derivative of $\sqrt{\langle v,v\rangle}$ is $2\langle v,h\rangle/(2\|v\|)$. Put $v=\xi+Y_1$, $h=D_i+Z_i$. Along $v+sh$ for $0\le s\le1$ the second derivative in $s$ is bounded by $K\|h\|^2$ since the segment stays away from zero. Integrating twice bounds the remainder by $\int_0^1(1-s)K\|h\|^2\,ds=K\|h\|^2/2$. Consequently
$$
e^{\nu t}(x_i-x_1)=DN_{\xi+Y_1}(e^{\nu t}D_i+e^{\nu t}Z_i)+O(e^{-\nu t})
 \longrightarrow DN_\xi((i-1)b)=(i-1)b .
$$
Subtract the expression for $j$ to get $(i-1)b-(j-1)b=(i-j)b$.

For $E\ne\{0\}$ define $\Delta=\lambda-\max\operatorname{spec}B$, the difference from the largest lower eigenvalue. In an orthonormal eigenbasis $Y_1(t)=e^{Ct}Y_1(0)$ multiplies each component by $e^{-(\lambda-\mu)t}$. Hence $\|Y_1(t)\|$ lies between the length of its initial slowest component times $e^{-\Delta t}$ and $\|Y_1(0)\|e^{-\Delta t}$. The first constant is nonzero outside another null subspace. The derivative above is the identity on $E$, so normalization preserves these bounds up to constant factors. For $E=\{0\}$ set $\Delta=+\infty$ and $x_1=\xi$.

Let $F=\max_i\|x_i-\xi\|$. The triangle inequality gives $\|x_2-x_1\|\le2F$ and $F\le\|x_1-\xi\|+\max_i\|x_i-x_1\|$. Almost surely $b\ne0$. Hence for all sufficiently large $t$, $\|x_2-x_1\|\ge\|b\|e^{-\nu t}/2$. If the slowest group exists, its initial component is also nonzero almost surely. With $r=\min(\Delta,\nu)$ these bounds imply $c e^{-rt}\le F(t)\le K e^{-rt}$ eventually for some $c,K>0$. Taking logs and multiplying by $-1/t$ reverses the order, giving
$$
r-\frac{\log K}{t}\le-\frac{\log F(t)}t\le r-\frac{\log c}{t}.
$$
Both ends tend to $r$, even when the rates coincide. In the paper's example $\lambda=1$ and the largest lower eigenvalue is $0.82$. The pair rate is $1/2=0.5$ while the rate to the limit is $\min(1-0.82,0.5)=0.18$.

---

[All chapters](README.md) · [Previous](08-dimension.md) · [Next](10-periods.md) · [Printable guide](consensus-guide.pdf)
