# Differentiating the angular correlation of a homogeneous function

For a real function $h$ and $-1\le u\le1$, let
$$
G_h(u)=\int_0^{2\pi} h(\cos t)\,h(\cos(t-\arccos u))\,dt.
$$
Suppose $h(rx)=r^p h(x)$ for every $r>0$ and every real $x$, with real $p\ge1$. Then
$$
\boxed{G_{h'}(u)=2p\,G_h'(u).}
$$
At $u=\pm1$ take the derivative from inside the interval. The value assigned to $h'(0)$ has no effect. The general question was posed in 2021. The project's Lean statement asks for the cubic example. The accompanying proof uses that same definition of $G$ for the full class of functions. [Original question](https://mathoverflow.net/questions/391045) · [Project statement](https://github.com/lefttosolve2/open-math-agents/blob/5b1665085c9703cf6f23111eb06391cccb6e9b89/statements/mo-391045.lean) · [Lean proof](HomogeneousCosine.lean)

## The calculation

Write $a=\arccos u$ and shift the integration variable by half the angle. Periodicity lets us use the product $h(x)h(y)$ with
$$
x=\cos(t+a/2),\quad y=\cos(t-a/2),\quad xy=\frac{\cos(2t)+u}{2}.
$$
Fix an interior $u$. Except for finitely many $t$ in one period, $x$ and $y$ are both nonzero. Differentiating $h(rx)=r^p h(x)$ at $r=1$ gives $x h'(x)=p h(x)$. Holding $t$ fixed and writing a dot for differentiation in $u$ now gives
$$
p\frac{d}{du}[h(x)h(y)]
=h'(x)h'(y)(\dot x y+x\dot y)
=\frac12 h'(x)h'(y).
$$
The two derivative factors have the same centered arguments. Integrating and shifting back gives the stated formula.

## Differentiation under the integral

Homogeneity forces $h(0)=0$ and
$$
h(x)=h(1)(\max(x,0))^p+h(-1)(\max(-x,0))^p.
$$
Hence $h$ is locally Lipschitz and differentiable away from zero, including for $p=1$ and unequal one-sided slopes. The product of the two centered factors is locally Lipschitz in the angle and the integration variable jointly. On the compact rectangle $[0,\pi]\times[0,2\pi]$ it has one Lipschitz bound. Near a fixed interior $u$ the map $u\mapsto\arccos u$ is Lipschitz too, so the difference quotients in the preceding calculation admit a constant integrable majorant. This proves the interchange even in the presence of a corner at zero.

The derivative $h'$ is bounded on $[-1,1]$ and is continuous away from zero, where it equals $p h(x)/x$. Dominated convergence gives continuity of $G_{h'}$ up to the endpoints. The interior derivative therefore tends to the claimed value there, giving the one-sided derivative since $G_h$ itself is continuous.

## The cubic example

For $h(x)=x^3$, the identity gives $G_{h'}=6G_h'$. Both factors in $G_{h'}$ contribute a factor of three. Explicitly,
$$
G_h(u)=\frac{\pi u(2u^2+3)}8,\qquad
G_{h'}(u)=\frac{9\pi(2u^2+1)}4.
$$
The finite Fourier calculation for the first identity uses $4\cos^3 t=3\cos t+\cos(3t)$ and integration of integer-frequency modes over a full period. [Kernel-checked cubic calculation](https://github.com/Oceanswave/open-math-agents/blob/b77b301b607f3f8a650c435e72c005f5fea81e48/proofs/mo-391045.lean)

There is also a Gaussian derivation. For a standard bivariate normal vector expressed in polar coordinates with independent Rayleigh radius and uniform angle, the Gaussian correlation is $G_h(u)\,\mathbb E[R^{2p}]/(2\pi)$. Price's theorem differentiates this Gaussian expectation in the correlation parameter. The derivative factors have degree $p-1$, and the ratio $\mathbb E[R^{2p}]/\mathbb E[R^{2p-2}]$ is $2p$. This recovers the same constant. [Voigtlaender, *A general version of Price's theorem*](https://arxiv.org/abs/1710.03576)

## Checking the Lean file

Use the project's pinned Lean and Mathlib environment with the catalogue statement available as `OMAStatements.S_mo_391045`. Running `lake env lean HomogeneousCosine.lean` checks the file and prints the axioms of its interior and closed-interval theorems.
