# The spectrum of a square with one corner cut off

Consider the polygon obtained by intersecting the square $[0,L]^2$ with $x+y\le L+c$, where $0\le c<L$. Write $d=L-c$. Its indicator defines a compact self-adjoint operator on $L^2[0,L]$,

$$
(Tf)(x)=\int_0^{\min(L,L+c-x)}f(y)\,dy.
$$

For $0<c<L$ the region has five sides. For $c=0$ it is the right triangle in [MathOverflow question 77514](https://mathoverflow.net/questions/77514). Elkies treated the triangular kernel in [*On the sums $\sum_{k=-\infty}^\infty(4k+1)^{-n}$*](https://doi.org/10.2307/3647742). The calculation below treats the entire one-parameter family of shapes after scaling.

## Eigenvalues and eigenfunctions

For each integer $k$, let $\omega_k$ be the unique real solution of

$$
d\omega_k+2\arctan(c\omega_k)=\pi/2+2\pi k.
$$

All the nonzero eigenvalues are $\lambda_k=1/\omega_k$. Each has a one-dimensional eigenspace spanned by

$$
f_k(x)=\cos\!\left(\omega_k\max(x-c,0)+\arctan(c\omega_k)\right).
$$

The left side of the frequency equation is continuous, strictly increasing and tends to opposite infinities at the two ends of the real line. It vanishes at zero, while the right side never does. The eigenvalues therefore have both signs and accumulate at zero. With $c=0$ and $L=\pi/2$, the formula gives $\lambda_k=1/(4k+1)$.

## Derivation

Every $L^2$ input belongs to $L^1$ on this finite interval. Its indefinite integral is absolutely continuous, so $Tf$ is continuous. For a nonzero eigenvalue, the continuous representative $Tf/\lambda$ satisfies the eigenvalue equation everywhere. It is constant, say $a$, on $[0,c]$, since the integration endpoint there is $L$. At $x=L$ the equation gives $f(L)=c\omega a$, where $\omega=1/\lambda$.

Put $p(t)=f(c+t)$ and $q(t)=f(c+d-t)$ on $[0,d]$. The fundamental theorem of calculus gives $p'=-\omega q$ and $q'=\omega p$ in the interior. Let $b=\arctan(c\omega)$ and $A=a/\cos b$. At $t=0$, the pair $(p,q)$ equals $(A\cos b,A\sin b)$. Hence throughout the interval

$$
p(t)=A\cos(\omega t+b),\qquad q(t)=A\sin(\omega t+b).
$$

For instance, subtract the displayed pair from $(p,q)$. The squared length of the difference has derivative zero and starts at zero. This argument applies to the real and imaginary parts separately for complex-valued inputs. A nonzero eigenfunction has $A\ne0$. The definitions swap $p$ and $q$ between the two ends of the interval. Consequently $\cos(\omega d+b)=\sin b$ and $\sin(\omega d+b)=\cos b$. Adding $b$ gives $\sin(\omega d+2b)=1$, which is exactly the frequency equation.

Conversely take any root and put $t=\max(x-c,0)$. The integral for the proposed eigenfunction splits at $c$, giving

$$
c\cos b+\frac{\sin(\omega(d-t)+b)-\sin b}{\omega}
=\frac{\cos(\omega t+b)}{\omega}.
$$

Here $\sin b=c\omega\cos b$ and the frequency equation gives $\sin(\omega(d-t)+b)=\cos(\omega t+b)$. The eigenfunction is nonzero at $x=0$. The classification also proves simplicity.

## The eigenvalue zero

If $Tf=0$ almost everywhere, continuity gives $Tf=0$ everywhere. Differentiating the indefinite integral on $(c,L)$ shows $f=0$ almost everywhere on $(c,L)$, and evaluating at $L$ gives $\int_0^c f=0$. These conditions also suffice. Thus if $c>0$ the nullspace consists of the zero-mean functions supported on $[0,c]$ and is infinite-dimensional. If $c=0$ the operator is injective. In either case zero belongs to the spectrum as the limit of the nonzero eigenvalues. The kernel is bounded and symmetric on a finite square, so the compact self-adjoint spectral theorem accounts for the rest of the spectrum.

## Lean verification

[PolygonSpectrum.lean](PolygonSpectrum.lean) contains a proof for the real-valued continuous eigenfunctions. The theorem **frequency_eigenpair** gives a unique root for every integer, a nonzero mode, and its integral identity on the whole interval. The theorem **classify** gives the converse and the scalar-multiple formula for any continuous eigenfunction satisfying the reciprocal-eigenvalue equation. The $L^2$ representative argument, compactness and the description of the nullspace above are given in prose.
