# Integral transforms of special functions

This synopsis collects the definitions and principal theorems of the
classical integral transforms, with the emphasis on specific transforms and
their special-function content rather than on general operator theory. It
covers the Fourier transform and its sine and cosine forms, the Laplace,
Mellin, Hilbert and Stieltjes transforms, Mellin–Barnes integrals, the
Hankel transform, the index transforms of Kontorovich–Lebedev and
Mehler–Fock type, the Abel and Radon transforms, the continuous wavelet
transform and the Weinstein transform. The [bibliography](SFIT-bib.md) and
the reference guide give the mathematical sources. Proofs, graphical
results, applications and purely numerical tables are outside its scope;
exact transform pairs and asymptotic expansions are within it. The synopsis
has 16 numbered sections. Statement $x.y$ is the $y$-th statement of
section $x$, and the reference guide follows the same sections.

Throughout, integrals are Lebesgue integrals unless they are explicitly
called principal-value or improper integrals. An improper integral
$\int_0^\infty$ is the limit of $\int_0^T$ as $T\to\infty$, and similarly at
a finite singular endpoint. A transform pair is asserted only on the
stated region of convergence; outside it the formula says nothing. The
complex variable of a transform is written $s=\sigma+i\tau$. Powers
$x^{s}$ with $x>0$ use the real logarithm of $x$. Other complex powers and
logarithms are principal branches, cut along $(-\infty,0]$, unless another
branch is stated.

The Fourier transform of an integrable function $f$ on $\mathbb R^n$ is
$$\hat f(\xi)=\mathcal Ff(\xi)=\int_{\mathbb R^n}f(x)\,e^{-2\pi i\,x\cdot\xi}\,dx,
\qquad\xi\in\mathbb R^n.$$
With this normalization the Fourier transform is unitary on $L^2$ and
$\hat{\hat f}(x)=f(-x)$. The other normalizations in the sources,
$\int f(x)e^{\pm i x\xi}\,dx$ with or without the factor $(2\pi)^{-n/2}$,
are obtained by rescaling $\xi$ and the transform; a statement taken from
such a source is restated here in the normalization above.

The Laplace transform of a locally integrable function $f$ on $[0,\infty)$
is
$$\mathcal Lf(s)=\int_0^\infty f(t)\,e^{-st}\,dt,$$
and the Mellin transform of a locally integrable function $f$ on
$(0,\infty)$ is
$$\mathcal Mf(s)=\int_0^\infty f(x)\,x^{s-1}\,dx.$$
The Hilbert transform on the line is
$$Hf(x)=\frac1\pi\,\mathrm{p.v.}\!\int_{-\infty}^{\infty}\frac{f(y)}{x-y}\,dy,$$
so that $\widehat{Hf}(\xi)=-i\,\mathrm{sgn}(\xi)\,\hat f(\xi)$.
Each later section states the normalization of its own transforms.

Special functions follow the NIST *Digital Library of Mathematical
Functions*: $\Gamma$ is Euler's gamma function, $J_\nu$, $Y_\nu$, $I_\nu$
and $K_\nu$ are the Bessel and modified Bessel functions,
$P_\nu^{\mu}$ and $\mathsf P_\nu^{\mu}$ are the Legendre and Ferrers
functions, and ${}_pF_q$ is the generalized hypergeometric function. The
Gaussian is $e^{-\pi x^2}$, $\mathbf 1_A$ is the indicator function of a set
$A$, and $\mathrm{sgn}$ is the sign function.
$\mathcal S(\mathbb R^n)$ is the Schwartz space of rapidly decreasing
smooth functions and $\mathcal S'(\mathbb R^n)$ the space of tempered
distributions.

## 1. The Fourier transform on L¹ and the Schwartz space

The Fourier transform $\hat f(\xi)=\int_{\mathbb R^n}f(x)e^{-2\pi i x\cdot\xi}\,dx$
of the preamble is first defined on $L^1(\mathbb R^n)$, where it is a bounded
map into the continuous functions vanishing at infinity, and on the Schwartz
space, where it is a topological isomorphism with an explicit inverse. The
inverse transform is $f^\vee(x)=\hat f(-x)=\int\hat f(\xi)e^{2\pi i x\cdot\xi}\,d\xi$.
This section collects the algebraic rules, the inversion theorems, the
transform of radial functions through Bessel functions, and the classical
exact pairs. Write $\tau_yf(x)=f(x-y)$ and $\tilde f(x)=f(-x)$.

* **1.1. Definition and basic bound.** For $f\in L^1(\mathbb R^n)$ the
  integral defining $\hat f(\xi)$ converges absolutely for every
  $\xi\in\mathbb R^n$. The map $f\mapsto\hat f$ is linear,
  $\|\hat f\|_{L^\infty}\le\|f\|_{L^1}$, and $\hat f$ is uniformly continuous
  on $\mathbb R^n$. Moreover $\widehat{\bar f}=\overline{\hat{\tilde f}}$ and
  $\hat{\tilde f}=\tilde{\hat f}$.

* **1.2. Riemann–Lebesgue lemma.** If $f\in L^1(\mathbb R^n)$, then
  $\hat f(\xi)\to0$ as $|\xi|\to\infty$. Together with 1.1, $\mathcal F$ maps
  $L^1(\mathbb R^n)$ continuously into $C_0(\mathbb R^n)$.

* **1.3. Multiplication formula.** If $f,g\in L^1(\mathbb R^n)$, then
  $$\int_{\mathbb R^n}f(x)\,\hat g(x)\,dx=\int_{\mathbb R^n}\hat f(x)\,g(x)\,dx,$$
  both integrals converging absolutely.

* **1.4. Convolution theorem.** If $f,g\in L^1(\mathbb R^n)$, then
  $f*g(x)=\int f(x-y)g(y)\,dy$ converges absolutely for almost every $x$,
  $f*g\in L^1(\mathbb R^n)$, and $\widehat{f*g}=\hat f\,\hat g$ everywhere.

* **1.5. Translation, modulation, dilation and rotation.** Let
  $f\in L^1(\mathbb R^n)$, $y\in\mathbb R^n$, $t>0$ and let $A$ be a real
  orthogonal $n\times n$ matrix. Then
  $$\widehat{\tau_yf}(\xi)=e^{-2\pi i y\cdot\xi}\hat f(\xi),\qquad
  \bigl(e^{2\pi i x\cdot y}f(x)\bigr)^\wedge(\xi)=\hat f(\xi-y),$$
  $$\bigl(f(tx)\bigr)^\wedge(\xi)=t^{-n}\hat f(\xi/t),\qquad
  \widehat{f\circ A}(\xi)=\hat f(A\xi).$$
  Consequently the Fourier transform of a radial integrable function is
  radial. If $f\in L^1(\mathbb R^n)$ and $g\in L^1(\mathbb R^m)$, the function
  $f(x)g(x')$ on $\mathbb R^{n+m}$ has transform $\hat f(\xi)\hat g(\xi')$.

* **1.6. Differentiation and multiplication by the variable.** For
  $f\in\mathcal S(\mathbb R^n)$ and every multi-index $\alpha$,
  $$\widehat{\partial^\alpha f}(\xi)=(2\pi i\xi)^\alpha\hat f(\xi),\qquad
  \partial^\alpha\hat f(\xi)=\bigl((-2\pi i x)^\alpha f(x)\bigr)^\wedge(\xi).$$
  More generally, if $f$ is measurable with $|f(x)|\le C(1+|x|)^{-N}$ for
  some $N>n+1$, then $\hat f\in C^M(\mathbb R^n)$ for every integer $M$ with
  $1\le M<N-n$, and the second formula holds for $|\alpha|\le M$.

* **1.7. The Schwartz space.** $\mathcal F$ maps $\mathcal S(\mathbb R^n)$
  onto itself and is a homeomorphism for the Fréchet topology of
  $\mathcal S$. On $\mathcal S$ the inversion formula
  $(\hat f)^\vee=f=(f^\vee)^\wedge$ holds pointwise, and for
  $f,h\in\mathcal S(\mathbb R^n)$
  $$\int f\,\bar h\,dx=\int\hat f\,\overline{\hat h}\,d\xi,\qquad
  \|f\|_{L^2}=\|\hat f\|_{L^2}.$$
  Products and convolutions of Schwartz functions are Schwartz functions,
  and $\widehat{fg}=\hat f*\hat g$ for $f,g\in\mathcal S(\mathbb R^n)$.

* **1.8. The Gaussian.** The function $e^{-\pi|x|^2}$ on $\mathbb R^n$ is
  equal to its own Fourier transform. More generally, for $a\in\mathbb C$
  with $\mathrm{Re}\,a>0$,
  $$\bigl(e^{-\pi a|x|^2}\bigr)^\wedge(\xi)=a^{-n/2}\,e^{-\pi|\xi|^2/a},$$
  with the principal branch of $a^{-n/2}$. The family
  $K_\delta(x)=\delta^{-n/2}e^{-\pi|x|^2/\delta}$, $\delta>0$, has
  $\int K_\delta=1$ and $\widehat{K_\delta}(\xi)=e^{-\pi\delta|\xi|^2}$.

* **1.9. Inversion and uniqueness on L¹.** If $f\in L^1(\mathbb R^n)$ and
  $\hat f\in L^1(\mathbb R^n)$, then
  $$f(x)=\int_{\mathbb R^n}\hat f(\xi)\,e^{2\pi i x\cdot\xi}\,d\xi$$
  for almost every $x$, and for every $x$ if $f$ is continuous; in
  particular $f$ agrees almost everywhere with a function in
  $C_0(\mathbb R^n)$. If $f\in L^1(\mathbb R^n)$ and $\hat f=0$, then $f=0$
  almost everywhere. If $f\in L^1$ is continuous at $0$ and
  $\hat f\ge0$, then $\hat f\in L^1$ and $f(0)=\int\hat f$.

* **1.10. Pointwise Fourier integral theorem.** Let $f\in L^1(\mathbb R)$
  and let $x\in\mathbb R$ be such that $f$ has bounded variation on a
  neighbourhood of $x$. Then
  $$\tfrac12\bigl(f(x+0)+f(x-0)\bigr)=\lim_{R\to\infty}
  \int_{-R}^{R}\hat f(\xi)\,e^{2\pi i x\xi}\,d\xi .$$

* **1.11. Radial functions and Bessel functions.** Let
  $f(x)=f_0(|x|)$ be radial with $f\in L^1(\mathbb R^n)$, that is
  $\int_0^\infty|f_0(r)|r^{n-1}\,dr<\infty$. Then for $\xi\ne0$
  $$\hat f(\xi)=\frac{2\pi}{|\xi|^{(n-2)/2}}\int_0^\infty
  f_0(r)\,J_{n/2-1}(2\pi r|\xi|)\,r^{n/2}\,dr,$$
  the integral converging absolutely. For $n=1$ this is
  $\hat f(\xi)=2\int_0^\infty f_0(r)\cos(2\pi r\xi)\,dr$, since
  $J_{-1/2}(t)=(2/\pi t)^{1/2}\cos t$.

* **1.12. Ball and Bochner–Riesz pairs.** Let $\lambda\in\mathbb C$ with
  $\mathrm{Re}\,\lambda>-1$ and put $m_\lambda(x)=(1-|x|^2)^\lambda$ for
  $|x|<1$, $m_\lambda(x)=0$ for $|x|\ge1$. Then $m_\lambda\in
  L^1(\mathbb R^n)$ and for $\xi\ne0$
  $$\widehat{m_\lambda}(\xi)=\frac{\Gamma(\lambda+1)}{\pi^\lambda}\,
  \frac{J_{n/2+\lambda}(2\pi|\xi|)}{|\xi|^{n/2+\lambda}}.$$
  For $\lambda=0$ the indicator of the unit ball has transform
  $|\xi|^{-n/2}J_{n/2}(2\pi|\xi|)$, with value $\pi^{n/2}/\Gamma(n/2+1)$ at
  $\xi=0$. For $n=1$ and $\lambda=-\tfrac12$ this gives
  $\bigl((1-x^2)_+^{-1/2}\bigr)^\wedge(\xi)=\pi J_0(2\pi|\xi|)$; conversely
  the improper integral $\int_{-\infty}^\infty J_0(2\pi x)e^{-2\pi i x\xi}dx$
  equals $\pi^{-1}(1-\xi^2)^{-1/2}$ for $|\xi|<1$ and $0$ for $|\xi|>1$.

* **1.13. Exponential and Poisson kernels.** On $\mathbb R^n$,
  $$\bigl(e^{-2\pi|x|}\bigr)^\wedge(\xi)=
  \frac{\Gamma\bigl(\frac{n+1}2\bigr)}{\pi^{(n+1)/2}}\,
  \frac1{(1+|\xi|^2)^{(n+1)/2}} .$$
  Equivalently, the Poisson kernel
  $P_t(x)=\Gamma(\frac{n+1}2)\pi^{-(n+1)/2}\,t\,(t^2+|x|^2)^{-(n+1)/2}$,
  $t>0$, satisfies $\widehat{P_t}(\xi)=e^{-2\pi t|\xi|}$, and
  $P_s*P_t=P_{s+t}$ for $s,t>0$. For $n=1$:
  $P_t(x)=t/\bigl(\pi(x^2+t^2)\bigr)$ and
  $\bigl(e^{-2\pi|x|}\bigr)^\wedge(\xi)=1/\bigl(\pi(1+\xi^2)\bigr)$.

* **1.14. Algebraic decay and the Macdonald function.** For
  $\nu\in\mathbb C$ with $\mathrm{Re}\,\nu>0$, the function
  $(1+x^2)^{-\nu-1/2}$ lies in $L^1(\mathbb R)$ and, for $\xi\ne0$,
  $$\bigl((1+x^2)^{-\nu-1/2}\bigr)^\wedge(\xi)=
  \frac{2\pi^{\nu+1/2}}{\Gamma(\nu+\frac12)}\,|\xi|^{\nu}K_\nu(2\pi|\xi|).$$
  The case $\nu=\frac12$ is the one-dimensional case of 1.13. For
  $-\frac12<\mathrm{Re}\,\nu\le0$ the same formula holds with the
  defining integral taken as an improper integral.

* **1.15. Hyperbolic secant.** The function $\mathrm{sech}(\pi x)$ is equal
  to its own Fourier transform on $\mathbb R$. For $\mathrm{Re}\,\nu>0$,
  $$\bigl(\mathrm{sech}^\nu(\pi x)\bigr)^\wedge(\xi)=
  \frac{2^{\nu-1}}{\pi\,\Gamma(\nu)}\,
  \Gamma\Bigl(\frac\nu2+i\xi\Bigr)\Gamma\Bigl(\frac\nu2-i\xi\Bigr),$$
  and for $0\le a<1$
  $$\Bigl(\frac{\sin\pi a}{2(\cosh\pi x+\cos\pi a)}\Bigr)^\wedge(\xi)
  =\frac{\sinh(2\pi a\xi)}{\sinh(2\pi\xi)},$$
  the right side having the value $a$ at $\xi=0$.

* **1.16. Indicator and triangle.** On $\mathbb R$,
  $$\bigl(\mathbf 1_{[-1,1]}\bigr)^\wedge(\xi)=\frac{\sin2\pi\xi}{\pi\xi},
  \qquad
  \bigl((1-|x|)_+\bigr)^\wedge(\xi)=\Bigl(\frac{\sin\pi\xi}{\pi\xi}\Bigr)^2,$$
  with the values $2$ and $1$ at $\xi=0$. The second transform is
  integrable and 1.9 applies; the first is not, and the Dirichlet kernel
  $\int_{-R}^{R}e^{2\pi i x\xi}d\xi=\sin(2\pi Rx)/(\pi x)$ gives the
  truncated inversion $\int_{-R}^R\hat f(\xi)e^{2\pi ix\xi}d\xi=f*D_R(x)$
  for $f$ continuous with $|f(x)|\le A(1+x^2)^{-1}$.

## 2. The Fourier transform on L² and Lᵖ

The Fourier transform extends from $L^1\cap L^2$ to a unitary operator on
$L^2(\mathbb R^n)$, and by interpolation to a bounded operator
$L^p\to L^{p'}$ for $1\le p\le2$, where $p'=p/(p-1)$. This section states
the Plancherel and Hausdorff–Young theorems, the uncertainty principle, the
Hermite eigenbasis, the Paley–Wiener theorems relating support of
$\hat f$ to analyticity of $f$, and the Fourier cosine and sine transforms
on $(0,\infty)$, normalized here as
$$\mathcal F_cf(\xi)=2\int_0^\infty f(x)\cos(2\pi x\xi)\,dx,\qquad
\mathcal F_sf(\xi)=2\int_0^\infty f(x)\sin(2\pi x\xi)\,dx,\qquad\xi>0.$$
If $f_e$ and $f_o$ are the even and odd extensions of $f$ to $\mathbb R$,
then $\widehat{f_e}=\mathcal F_cf$ and $\widehat{f_o}=-i\,\mathcal F_sf$
on $(0,\infty)$.

* **2.1. Plancherel theorem.** For $f\in L^1\cap L^2(\mathbb R^n)$,
  $\|\hat f\|_{L^2}=\|f\|_{L^2}$. Hence $\mathcal F$ extends uniquely to a
  bounded operator on $L^2(\mathbb R^n)$, still written $f\mapsto\hat f$,
  which is an isometry. For every $f\in L^2(\mathbb R^n)$,
  $$\hat f=\lim_{N\to\infty}\int_{|x|\le N}f(x)e^{-2\pi ix\cdot\xi}\,dx
  \quad\text{in }L^2(\mathbb R^n),$$
  and on $L^1\cap L^2$ the extension agrees almost everywhere with the
  integral of 1.1.

* **2.2. Unitarity and inversion on L².** The operator $\mathcal F$ is a
  unitary operator of $L^2(\mathbb R^n)$ onto itself. Its inverse is
  $\mathcal F^{-1}f(x)=\hat f(-x)$ almost everywhere, so that
  $\mathcal F^2f=\tilde f$ and $\mathcal F^4=I$. For $f,g\in L^2$,
  $$\int f\,\bar g\,dx=\int\hat f\,\overline{\hat g}\,d\xi,\qquad
  \int f\,\hat g\,dx=\int\hat f\,g\,dx.$$

* **2.3. Lᵖ and the Hausdorff–Young inequality.** For $1<p<2$, write
  $f\in L^p(\mathbb R^n)$ as $f=f_1+f_2$ with $f_1\in L^1$, $f_2\in L^2$ and
  put $\hat f=\hat f_1+\hat f_2$; this is independent of the
  decomposition. For $1\le p\le2$,
  $$\|\hat f\|_{L^{p'}}\le\|f\|_{L^p}.$$
  The best constant is $B_p^n$ with
  $B_p=\bigl(p^{1/p}\,(p')^{-1/p'}\bigr)^{1/2}$, so that
  $\|\hat f\|_{L^{p'}}\le B_p^n\|f\|_{L^p}$ and $B_p<1$ for $1<p<2$.

* **2.4. Heisenberg uncertainty principle.** For $f\in\mathcal
  S(\mathbb R^n)$ and all $y,z\in\mathbb R^n$,
  $$\|f\|_{L^2}^2\le\frac{4\pi}{n}
  \Bigl(\int|x-y|^2|f(x)|^2dx\Bigr)^{1/2}
  \Bigl(\int|\xi-z|^2|\hat f(\xi)|^2d\xi\Bigr)^{1/2}.$$
  For $n=1$, $y=z=0$ and $\|f\|_{L^2}=1$ this reads
  $\bigl(\int x^2|f|^2\bigr)\bigl(\int\xi^2|\hat f|^2\bigr)\ge1/(16\pi^2)$,
  with equality if and only if $f(x)=Ae^{-Bx^2}$ with $B>0$ and
  $|A|^2=(2B/\pi)^{1/2}$. The one-dimensional inequality remains valid for
  $f\in L^2(\mathbb R)$ with $xf$, $\xi\hat f\in L^2$ and
  $|x|^{1/2}f(x)\to0$ as $|x|\to\infty$.

* **2.5. Hermite functions.** Let
  $h_k(x)=(-1)^ke^{x^2/2}\frac{d^k}{dx^k}e^{-x^2}=H_k(x)e^{-x^2/2}$,
  $k\ge0$, with $H_k$ the Hermite polynomial, so that
  $\sum_{k\ge0}h_k(x)t^k/k!=e^{-x^2/2+2tx-t^2}$. Then $h_k\in\mathcal S$,
  $-h_k''+x^2h_k=(2k+1)h_k$, the $h_k$ are mutually orthogonal in
  $L^2(\mathbb R)$ with $\int h_k^2=\pi^{1/2}2^kk!$, and a Schwartz function
  orthogonal to every $h_k$ vanishes. The rescaled functions
  $h_k^*(x)=h_k\bigl((2\pi)^{1/2}x\bigr)$ satisfy
  $$\widehat{h_k^*}=(-i)^k\,h_k^*.$$

* **2.6. Spectrum of the Fourier transform.** The eigenvalues of
  $\mathcal F$ on $\mathcal S(\mathbb R)$ (and on $L^2(\mathbb R)$) are
  exactly $1,-i,-1,i$, the fourth roots of unity; each is attained by some
  $h_k^*$, namely $(-i)^k$ by $h_k^*$, and no other value is possible since
  $\mathcal F^4=I$.

* **2.7. Fourier support and compact support.** If
  $f\in L^1(\mathbb R^n)$ has compact support, then $\hat f$ extends to an
  entire function on $\mathbb C^n$; consequently $f$ and $\hat f$ cannot
  both have compact support unless $f=0$ almost everywhere.

* **2.8. Paley–Wiener theorem.** Let $R>0$. An entire function $F$ on
  $\mathbb C$ is of exponential type at most $2\pi R$, that is
  $|F(z)|\le C_\varepsilon e^{(2\pi R+\varepsilon)|z|}$ for every
  $\varepsilon>0$, and has $F|_{\mathbb R}\in L^2(\mathbb R)$, if and only if
  $$F(z)=\int_{-R}^{R}\varphi(\xi)\,e^{2\pi iz\xi}\,d\xi$$
  for some $\varphi\in L^2(-R,R)$. In that case $\varphi$ is the
  restriction of the $L^2$ Fourier transform of $F|_{\mathbb R}$, which
  vanishes almost everywhere outside $[-R,R]$.

* **2.9. Paley–Wiener theorem for a half-line.** For $f\in L^2(\mathbb R)$
  the following are equivalent: (a) $\hat f(\xi)=0$ for almost every
  $\xi<0$; (b) there is $F$ holomorphic on $\{\mathrm{Im}\,z>0\}$ with
  $\sup_{y>0}\int|F(x+iy)|^2dx<\infty$ and
  $\int|F(x+iy)-f(x)|^2dx\to0$ as $y\to0^+$. Then
  $F(z)=\int_0^\infty\hat f(\xi)e^{2\pi iz\xi}d\xi$.

* **2.10. Analyticity in a strip.** Let $f\in L^2(\mathbb R)$ and $a>0$.
  Then $f$ is the restriction to $\mathbb R$ of a function $F$ holomorphic
  in $\{|\mathrm{Im}\,z|<a\}$ with $\int|F(x+iy)|^2dx\le C$ for $|y|<a$ if
  and only if $e^{2\pi a|\xi|}\hat f(\xi)\in L^2(\mathbb R)$.

* **2.11. Sampling theorem.** Let $f$ be continuous on $\mathbb R$ with
  $|f(x)|\le A(1+x^2)^{-1}$, and suppose $\hat f(\xi)=0$ for
  $|\xi|>\frac12$. Then for every $x\in\mathbb R$
  $$f(x)=\sum_{n\in\mathbb Z}f(n)\,\frac{\sin\pi(x-n)}{\pi(x-n)},\qquad
  \int_{-\infty}^{\infty}|f(x)|^2dx=\sum_{n\in\mathbb Z}|f(n)|^2 .$$
  If $\lambda>1$, also $f(x)=\sum_n\lambda^{-1}f(n/\lambda)
  K_\lambda(x-n/\lambda)$ with
  $K_\lambda(y)=(\cos\pi y-\cos\pi\lambda y)/\bigl(\pi^2(\lambda-1)y^2\bigr)$.

* **2.12. Cosine and sine transforms: inversion.** Let
  $f\in L^1(0,\infty)$. Then $\mathcal F_cf$ and $\mathcal F_sf$ are
  bounded and continuous, and tend to $0$ at infinity. If $x>0$ and $f$
  has bounded variation on a neighbourhood of $x$, then
  $$\tfrac12\bigl(f(x+0)+f(x-0)\bigr)
  =\lim_{R\to\infty}2\int_0^R\mathcal F_cf(\xi)\cos(2\pi x\xi)\,d\xi
  =\lim_{R\to\infty}2\int_0^R\mathcal F_sf(\xi)\sin(2\pi x\xi)\,d\xi.$$

* **2.13. Cosine and sine transforms on L².** $\mathcal F_c$ and
  $\mathcal F_s$ extend from $L^1\cap L^2(0,\infty)$ to unitary operators
  of $L^2(0,\infty)$ satisfying $\mathcal F_c^2=\mathcal F_s^2=I$. For
  $f,g\in L^2(0,\infty)$,
  $$\int_0^\infty\mathcal F_cf\,\overline{\mathcal F_cg}\,d\xi
  =\int_0^\infty f\,\bar g\,dx
  =\int_0^\infty\mathcal F_sf\,\overline{\mathcal F_sg}\,d\xi .$$
  For $f\in L^1(0,\infty)$ and $a>0$ one has
  $\mathcal F_c[f(ax)](\xi)=a^{-1}\mathcal F_cf(\xi/a)$, and likewise for
  $\mathcal F_s$.

* **2.14. Cosine convolution theorem.** For $f,g\in L^1(0,\infty)$ put
  $$h(x)=\int_0^\infty f(y)\bigl[g(x+y)+g(|x-y|)\bigr]dy,\qquad x>0.$$
  Then $h\in L^1(0,\infty)$ and $\mathcal F_ch=\mathcal F_cf\cdot
  \mathcal F_cg$.

* **2.15. Cosine and sine pairs.** For $\mathrm{Re}\,a>0$ and $\xi>0$,
  $$\mathcal F_c\bigl(e^{-2\pi ax}\bigr)(\xi)=\frac{a}{\pi(a^2+\xi^2)},
  \qquad
  \mathcal F_s\bigl(e^{-2\pi ax}\bigr)(\xi)=\frac{\xi}{\pi(a^2+\xi^2)},$$
  and for $a>0$, by 2.13,
  $\mathcal F_c\bigl((x^2+a^2)^{-1}\bigr)(\xi)=(\pi/a)e^{-2\pi a\xi}$ and
  $\mathcal F_s\bigl(x(x^2+a^2)^{-1}\bigr)(\xi)=\pi e^{-2\pi a\xi}$, the
  last as an improper integral. Also $\mathcal F_c(e^{-\pi x^2})=
  e^{-\pi\xi^2}$ and $\mathcal F_s(xe^{-\pi x^2})=\xi e^{-\pi\xi^2}$.

## 3. Tempered distributions and Poisson summation

The Fourier transform extends by duality to the space
$\mathcal S'(\mathbb R^n)$ of tempered distributions. There it acts on
Dirac masses, polynomials, homogeneous distributions such as $|x|^{z}$ and
principal values, and the Paley–Wiener–Schwartz theorem characterizes the
transforms of distributions of compact support. The Poisson summation
formula identifies the periodization of $f$ with the Fourier series built
from $\hat f$ on the lattice; the theta functional equation and classical
partial-fraction sums follow. The pairing $\langle u,\varphi\rangle$ is
bilinear.

* **3.1. Fourier transform of tempered distributions.** For
  $u\in\mathcal S'(\mathbb R^n)$ define $\hat u$ and $u^\vee$ by
  $\langle\hat u,\varphi\rangle=\langle u,\hat\varphi\rangle$ and
  $\langle u^\vee,\varphi\rangle=\langle u,\varphi^\vee\rangle$,
  $\varphi\in\mathcal S$. Then $\hat u,u^\vee\in\mathcal S'$,
  $(\hat u)^\vee=u=(u^\vee)^\wedge$, and $u\mapsto\hat u$ is a linear
  bijection of $\mathcal S'$ that is sequentially continuous: if
  $u_j\to u$ in $\mathcal S'$ then $\hat u_j\to\hat u$. On
  $L^p(\mathbb R^n)\subset\mathcal S'$, $1\le p\le2$, it agrees with the
  transforms of 1.1 and 2.3, and $L^p$ convergence implies $\mathcal S'$
  convergence for $1\le p\le\infty$.

* **3.2. Operational rules.** For $u\in\mathcal S'(\mathbb R^n)$,
  $f\in\mathcal S$, $y\in\mathbb R^n$, $a>0$ and a multi-index $\alpha$,
  $$(\tau_yu)^\wedge=e^{-2\pi iy\cdot\xi}\hat u,\quad
  (e^{2\pi ix\cdot y}u)^\wedge=\tau_y\hat u,\quad
  (\partial^\alpha u)^\wedge=(2\pi i\xi)^\alpha\hat u,\quad
  \partial^\alpha\hat u=\bigl((-2\pi ix)^\alpha u\bigr)^\wedge,$$
  $$\widehat{f*u}=\hat f\,\hat u,\qquad\widehat{fu}=\hat f*\hat u,\qquad
  \hat{\tilde u}=\tilde{\hat u},$$
  and the dilation $\delta^au$, $\langle\delta^au,\varphi\rangle=
  a^{-n}\langle u,\varphi(\cdot/a)\rangle$, satisfies
  $(\delta^au)^\wedge=a^{-n}\delta^{1/a}\hat u$. Here $f*u$ is the
  $C^\infty$ function $x\mapsto\langle u,f(x-\cdot)\rangle$, of polynomial
  growth with all its derivatives.

* **3.3. Dirac masses, exponentials and polynomials.** In
  $\mathcal S'(\mathbb R^n)$,
  $$\hat\delta_0=1,\qquad\widehat{\delta_{x_0}}(\xi)=e^{-2\pi ix_0\cdot\xi},
  \qquad(\partial^\alpha\delta_0)^\wedge=(2\pi i\xi)^\alpha,$$
  $$\hat1=\delta_0,\qquad\bigl(e^{2\pi ix\cdot x_0}\bigr)^\wedge
  =\delta_{x_0},\qquad(x^\alpha)^\wedge=\Bigl(\frac{i}{2\pi}\Bigr)^{|\alpha|}
  \partial^\alpha\delta_0 .$$

* **3.4. Distributions with point support.** If $u\in\mathcal S'$ is
  supported in $\{x_0\}$, then $u=\sum_{|\alpha|\le k}a_\alpha\partial^\alpha
  \delta_{x_0}$ for some $k$ and complex $a_\alpha$. Hence if $\hat u$ is
  supported in $\{\xi_0\}$, then $u$ is $e^{2\pi ix\cdot\xi_0}$ times a
  polynomial; if $\hat u$ is supported at the origin, $u$ is a polynomial.
  In particular a tempered distribution $u$ with $\Delta u=0$ is a harmonic
  polynomial, and a bounded harmonic function on $\mathbb R^n$ is constant.

* **3.5. Homogeneity.** A distribution $u\in\mathcal S'(\mathbb R^n)$ is
  homogeneous of degree $\gamma\in\mathbb C$ if
  $\langle u,\varphi(\cdot/\lambda)\rangle=\lambda^{n+\gamma}
  \langle u,\varphi\rangle$ for all $\lambda>0$ and $\varphi\in\mathcal S$.
  Then $u$ is homogeneous of degree $\gamma$ if and only if $\hat u$ is
  homogeneous of degree $-n-\gamma$. The Dirac mass $\delta_0$ is
  homogeneous of degree $-n$.

* **3.6. The Riesz family |x|^z.** For $z\in\mathbb C$ with
  $\mathrm{Re}\,z>-n$ let $u_z$ be the locally integrable function
  $$u_z(x)=\frac{\pi^{(z+n)/2}}{\Gamma\bigl(\frac{z+n}2\bigr)}\,|x|^z .$$
  For each $\varphi\in\mathcal S$ the map $z\mapsto\langle u_z,\varphi
  \rangle$ extends to an entire function, defining $u_z\in\mathcal S'$ for
  all $z\in\mathbb C$, homogeneous of degree $z$. For every
  $z\in\mathbb C$,
  $$\widehat{u_z}=u_{-n-z}.$$
  In particular, for $0<\mathrm{Re}\,\alpha<n$,
  $$\bigl(|x|^{-\alpha}\bigr)^\wedge(\xi)=\pi^{\alpha-n/2}\,
  \frac{\Gamma\bigl(\frac{n-\alpha}2\bigr)}{\Gamma\bigl(\frac\alpha2\bigr)}\,
  |\xi|^{\alpha-n},$$
  and at $z=-n$ the family degenerates to
  $u_{-n}=\pi^{n/2}\Gamma(n/2)^{-1}\delta_0$, the transform of the
  constant $u_0=\pi^{n/2}/\Gamma(n/2)$.

* **3.7. Principal value, sign and Heaviside.** The principal value
  $\langle\mathrm{p.v.}\tfrac1x,\varphi\rangle=\lim_{\varepsilon\to0^+}
  \int_{|x|\ge\varepsilon}\varphi(x)x^{-1}dx$ defines an element of
  $\mathcal S'(\mathbb R)$, and
  $$\Bigl(\mathrm{p.v.}\frac1x\Bigr)^\wedge=-i\pi\,\mathrm{sgn}\,\xi,\qquad
  (\mathrm{sgn}\,x)^\wedge=\frac1{i\pi}\,\mathrm{p.v.}\frac1\xi,\qquad
  \widehat{\mathbf 1_{[0,\infty)}}=\frac12\delta_0+\frac1{2\pi i}\,
  \mathrm{p.v.}\frac1\xi .$$
  The limits
  $(x\pm i0)^{-1}=\lim_{\varepsilon\to0^+}(x\pm i\varepsilon)^{-1}$ exist in
  $\mathcal S'$ and satisfy
  $$\frac1{x\pm i0}=\mathrm{p.v.}\frac1x\mp i\pi\delta_0,\qquad
  \Bigl(\frac1{x+i0}\Bigr)^\wedge=-2\pi i\,\mathbf 1_{[0,\infty)}(\xi),
  \qquad
  \Bigl(\frac1{x-i0}\Bigr)^\wedge=2\pi i\,\mathbf 1_{(-\infty,0]}(\xi).$$
  Consequently $\widehat{Hf}=-i\,\mathrm{sgn}(\xi)\hat f$ for the Hilbert
  transform of the preamble and $f\in\mathcal S(\mathbb R)$.

* **3.8. Distributions of compact support.** If $u\in\mathcal S'
  (\mathbb R^n)$ has compact support, then $\hat u$ is the restriction to
  $\mathbb R^n$ of the entire function $\hat u(\zeta)=
  \langle u,e^{-2\pi ix\cdot\zeta}\rangle$, $\zeta\in\mathbb C^n$; it is
  real analytic on $\mathbb R^n$, and it and all its derivatives have
  polynomial growth there. No nonzero $C_c^\infty$ function has a
  $C_c^\infty$ Fourier transform.

* **3.9. Paley–Wiener–Schwartz theorem.** Let $R>0$. An entire function
  $F$ on $\mathbb C$ is the Fourier transform $\hat u(\zeta)=
  \langle u,e^{-2\pi ix\zeta}\rangle$ of some $u\in\mathcal S'(\mathbb R)$
  supported in $[-R,R]$ if and only if $F$ is of exponential type at most
  $2\pi R$ and $|F(x)|\le C(1+|x|)^N$ on $\mathbb R$ for some $C,N$;
  equivalently, $|F(\zeta)|\le C(1+|\zeta|)^Ne^{2\pi R|\mathrm{Im}\,\zeta|}$
  on $\mathbb C$.

* **3.10. Bernstein inequality.** Let $f$ be a bounded function on
  $\mathbb R^n$ whose distributional Fourier transform is supported in the
  closed ball $\overline B(0,R)$. Then $f$ is smooth and for every
  multi-index $\alpha$
  $$\|\partial^\alpha f\|_{L^\infty}\le C_{\alpha,n}R^{|\alpha|}
  \|f\|_{L^\infty},$$
  with $C_{\alpha,n}$ depending only on $\alpha$ and $n$.

* **3.11. Poisson summation formula.** Let $f$ be continuous on
  $\mathbb R^n$ with $|f(x)|\le C(1+|x|)^{-n-\delta}$ for some
  $C,\delta>0$, and suppose $\sum_{m\in\mathbb Z^n}|\hat f(m)|<\infty$.
  Then for every $x\in\mathbb R^n$
  $$\sum_{k\in\mathbb Z^n}f(x+k)=\sum_{m\in\mathbb Z^n}\hat f(m)\,
  e^{2\pi im\cdot x},\qquad\text{in particular}\qquad
  \sum_{k\in\mathbb Z^n}f(k)=\sum_{m\in\mathbb Z^n}\hat f(m).$$
  The hypotheses hold for $f\in\mathcal S$, and for $n=1$ whenever $f$ and
  $\hat f$ are continuous with $|f(x)|,|\hat f(x)|\le A(1+x^2)^{-1}$. For
  arbitrary $f\in L^1(\mathbb R^n)$ the periodization
  $\sum_kf(x+k)$ converges absolutely for almost every $x$, lies in
  $L^1([0,1]^n)$ with norm at most $\|f\|_{L^1}$, and its $m$-th Fourier
  coefficient is $\hat f(m)$.

* **3.12. The Dirac comb.** The lattice comb
  $\mathrm{Ш}=\sum_{k\in\mathbb Z^n}\delta_k$ is a tempered distribution
  and $\widehat{\mathrm{Ш}}=\mathrm{Ш}$; that is, for
  $\varphi\in\mathcal S(\mathbb R^n)$,
  $\sum_k\hat\varphi(k)=\sum_k\varphi(k)$, which is 3.11 at $x=0$.

* **3.13. Theta functional equation.** For $\mathrm{Re}\,s>0$ let
  $\vartheta(s)=\sum_{n\in\mathbb Z}e^{-\pi n^2s}$. Then
  $$\vartheta(s)=s^{-1/2}\,\vartheta(1/s),$$
  with the principal branch of $s^{-1/2}$. More generally, applying 3.11 to
  $e^{-\pi tx^2}$, for $t>0$ and $a\in\mathbb R$,
  $$\sum_{n\in\mathbb Z}e^{-\pi t(n+a)^2}=t^{-1/2}\sum_{m\in\mathbb Z}
  e^{-\pi m^2/t}\,e^{2\pi ima}.$$

* **3.14. Theta and zeta.** For $s\in\mathbb C$ with $\mathrm{Re}\,s>1$,
  $$\pi^{-s/2}\,\Gamma\Bigl(\frac s2\Bigr)\zeta(s)=\frac12\int_0^\infty
  t^{s/2-1}\bigl(\vartheta(t)-1\bigr)\,dt .$$

* **3.15. Partial-fraction sums.** Poisson summation applied to the
  triangle function of 1.16 and to the Poisson kernel of 1.13 gives, for
  $\alpha\in\mathbb R\setminus\mathbb Z$ and $t>0$,
  $$\sum_{n\in\mathbb Z}\frac1{(n+\alpha)^2}=\frac{\pi^2}{\sin^2\pi\alpha},
  \qquad
  \frac1\pi\sum_{n\in\mathbb Z}\frac t{t^2+n^2}=\sum_{n\in\mathbb Z}
  e^{-2\pi t|n|}=\coth\pi t .$$
  Integrating the first identity gives
  $\lim_{N\to\infty}\sum_{|n|\le N}(n+\alpha)^{-1}=\pi\cot\pi\alpha$.

## 4. The Laplace transform: convergence, analyticity and inversion

In this section and the next, $f$ is a complex-valued function on
$(0,\infty)$ that is Lebesgue integrable on $(0,T)$ for every $T>0$, and
the Laplace integral $\mathcal Lf(s)=\int_0^\infty f(t)e^{-st}\,dt$ is the
improper integral $\lim_{T\to\infty}\int_0^T$. Write $F=\mathcal Lf$. Two
functions that agree almost everywhere have the same transform. The
statements cover the half-plane of simple and of absolute convergence,
analyticity and decay of the transform, uniqueness, the operational rules,
the convolution theorem, the two-sided transform and its link with the
Fourier transform, and the complex and real inversion formulas.

* **4.1. Half-plane of convergence.** If the Laplace integral of $f$
  converges at $s_0$, then it converges for every $s$ with
  $\mathrm{Re}\,s>\mathrm{Re}\,s_0$, and there
  $$F(s)=(s-s_0)\int_0^\infty e^{-(s-s_0)t}\,\varphi(t)\,dt,\qquad
  \varphi(t)=\int_0^t e^{-s_0\tau}f(\tau)\,d\tau,$$
  the last integral converging absolutely. Hence there is a unique
  $\sigma_c=\sigma_c(f)\in[-\infty,\infty]$, the **abscissa of
  convergence**, such that the integral converges for
  $\mathrm{Re}\,s>\sigma_c$ and diverges for $\mathrm{Re}\,s<\sigma_c$. On
  the line $\mathrm{Re}\,s=\sigma_c$ the integral may converge nowhere, at
  some points or everywhere: for $f(t)=(1+t)^{-1}$ one has $\sigma_c=0$, the
  integral diverges at $s=0$ and converges at $s=iy$, $y\ne0$; for
  $f(t)=(1+t^2)^{-1}$ it converges on the whole line.

* **4.2. Absolute convergence.** If $\int_0^\infty|f(t)|e^{-\mathrm{Re}(s_0)t}
  \,dt<\infty$, then the Laplace integral converges absolutely on the closed
  half-plane $\mathrm{Re}\,s\ge\mathrm{Re}\,s_0$, and there
  $|F(s)|\le\int_0^\infty|f(t)|e^{-\mathrm{Re}(s_0)t}\,dt$. The exact domain of
  absolute convergence is an open or a closed right half-plane with
  boundary abscissa $\sigma_a=\sigma_a(f)\in[-\infty,\infty]$, the
  **abscissa of absolute convergence**, and $\sigma_c\le\sigma_a$. The two
  abscissae can differ by any amount: there is an $f$ whose Laplace integral
  converges for every $s\in\mathbb C$ and converges absolutely for none, so
  $\sigma_c=-\infty$ and $\sigma_a=+\infty$. If $f\ge0$ almost everywhere,
  then $\sigma_a=\sigma_c$.

* **4.3. Abscissa of convergence and growth of the primitive.** Let
  $\Phi(t)=\int_0^tf(\tau)\,d\tau$, let $\Phi_\infty=\lim_{t\to\infty}\Phi(t)$
  if this limit exists and $\Phi_\infty=0$ otherwise, and for a function $g$
  on $[0,\infty)$ let
  $$\omega(g)=\inf\Bigl\{\omega\in\mathbb R:\ \sup_{t\ge0}e^{-\omega t}|g(t)|
  <\infty\Bigr\}\in[-\infty,\infty]$$
  be its exponential growth bound. Then $\sigma_c(f)=\omega(\Phi-\Phi_\infty)$.

* **4.4. Analyticity and differentiation of the transform.** $F$ is
  holomorphic in the open half-plane $\mathrm{Re}\,s>\sigma_c$, and for every
  $n\ge0$ and $\mathrm{Re}\,s>\sigma_c$,
  $$F^{(n)}(s)=\int_0^\infty(-t)^nf(t)\,e^{-st}\,dt,$$
  the integral converging there; that is, $\mathcal L[(-t)^nf](s)=F^{(n)}(s)$.
  If $f$ vanishes almost everywhere on $(T,\infty)$ for some $T>0$, then
  $F(s)=\int_0^Tf(t)e^{-st}\,dt$ is an entire function.

* **4.5. Singularity at the abscissa for positive functions (Landau).** If
  $f\ge0$ almost everywhere and $\sigma_c(f)$ is finite, then $F$ has no
  holomorphic extension to any neighbourhood of the real point $\sigma_c$.
  Consequently the abscissa of holomorphy of $F$, the infimum of the
  $\omega$ such that $F$ extends holomorphically to $\mathrm{Re}\,s>\omega$,
  equals $\sigma_c$. For general $f$ the abscissa of holomorphy may be
  strictly smaller than $\sigma_c$.

* **4.6. Behaviour as $|s|\to\infty$.** If the Laplace integral converges at
  some point, then for every $s_0\in\mathbb C$ and every $0\le\psi<\pi/2$,
  $F(s)\to0$ as $|s|\to\infty$ in the sector
  $|\arg(s-s_0)|\le\psi$; in particular $F(x)\to0$ as real $x\to+\infty$. If
  the integral converges absolutely at the real point $x_0$, then
  $F(s)\to0$ as $|s|\to\infty$ uniformly in the closed half-plane
  $\mathrm{Re}\,s\ge x_0$; in particular $F(x+iy)\to0$ as $|y|\to\infty$
  uniformly in $x\ge x_0$. In general, for every $\varepsilon>0$,
  $F(x+iy)=o(|y|)$ as $|y|\to\infty$, uniformly in
  $x\ge\sigma_c+\varepsilon$ (in every right half-plane if
  $\sigma_c=-\infty$). Thus a nonzero polynomial in $s$ is not the Laplace
  transform of a function.

* **4.7. Uniqueness (Lerch).** Let $f$ and $g$ have finite abscissae of
  convergence. If $\mathcal Lf(s)=\mathcal Lg(s)$ for all real $s$ greater than
  some $\lambda_0$, or merely at the points $s_n=a+nb$, $n=1,2,\dots$, with
  $b>0$ and $a$ real and greater than both abscissae, then $f=g$ almost
  everywhere. In that case $f(t)=g(t)$ at every $t>0$ at which both are
  continuous from the left, or both continuous from the right. A Laplace
  transform $F\not\equiv0$ is not a periodic function on its half-plane of
  convergence.

* **4.8. Linear substitutions.** Let $F=\mathcal Lf$ converge for
  $\mathrm{Re}\,s>\sigma_c$. Then, for $a>0$, $b>0$ and $d\in\mathbb C$,
  $$\mathcal L[f(at)](s)=\frac1aF\Bigl(\frac sa\Bigr)\quad
  (\mathrm{Re}\,s>a\sigma_c),\qquad
  \mathcal L[e^{-dt}f(t)](s)=F(s+d)\quad(\mathrm{Re}\,s>\sigma_c-\mathrm{Re}\,d),$$
  $$\mathcal L\bigl[f(t-b)\mathbf 1_{[b,\infty)}(t)\bigr](s)=e^{-bs}F(s),\qquad
  \mathcal L[f(t+b)](s)=e^{bs}\Bigl(F(s)-\int_0^bf(t)e^{-st}\,dt\Bigr),$$
  the last two for $\mathrm{Re}\,s>\sigma_c$.

* **4.9. Integration and differentiation of the original.** (a) If the
  Laplace integral of $f$ converges at a real point $x_0>0$ and
  $\Phi(t)=\int_0^tf$, then $\mathcal L\Phi$ converges at $x_0$,
  $\Phi(t)=o(e^{x_0t})$ as $t\to\infty$, $\mathcal L\Phi$ converges
  absolutely for $\mathrm{Re}\,s>x_0$, and
  $\mathcal L\Phi(s)=F(s)/s$ at $s=x_0$ and for $\mathrm{Re}\,s>x_0$. The
  restriction $x_0>0$ cannot be dropped. (b) Let $n\ge1$ and suppose that
  $f,f',\dots,f^{(n-1)}$ are absolutely continuous on every $[\delta,T]$ with
  $0<\delta<T$, and that $f^{(n)}$ is integrable on every $(0,T)$. If
  $\mathcal Lf^{(n)}$ converges at a real point $x_0>0$, then the limits
  $f^{(k)}(0+)$, $0\le k\le n-1$, exist, $\mathcal Lf$ converges at $x_0$, and
  $$\mathcal L[f^{(n)}](s)=s^nF(s)-\sum_{k=0}^{n-1}s^{n-1-k}f^{(k)}(0+)$$
  at $s=x_0$ and for $\mathrm{Re}\,s>x_0$.

* **4.10. Convolution theorem.** For $f_1,f_2$ integrable on every
  $(0,T)$, the convolution
  $(f_1*f_2)(t)=\int_0^tf_1(\tau)f_2(t-\tau)\,d\tau$ is defined for almost
  every $t$ and is integrable on every $(0,T)$. It is continuous on
  $(0,\infty)$ when $f_1$ and $f_2$ are moreover bounded on every $[\delta,T]$
  with $0<\delta<T$, but in general it need not agree almost everywhere with a
  continuous function: for $f_1(t)=t^{-1/2}$ and $f_2(t)=|1-t|^{-1/2}$ it is
  unbounded near $t=1$. If $\mathcal Lf_1$ and $\mathcal Lf_2$ converge absolutely at
  $s_0$, then $\mathcal L(f_1*f_2)$ converges absolutely at $s_0$ and
  $\mathcal L(f_1*f_2)=\mathcal Lf_1\cdot\mathcal Lf_2$ for
  $\mathrm{Re}\,s\ge\mathrm{Re}\,s_0$. If $\mathcal Lf_1$ converges absolutely
  and $\mathcal Lf_2$ converges at $s_0$, then $\mathcal L(f_1*f_2)$
  converges at $s_0$ and the product formula holds at $s_0$ and for
  $\mathrm{Re}\,s>\mathrm{Re}\,s_0$. Convergence of both transforms at $s_0$
  without absolute convergence of either is not enough: $J_0*J_0=\sin$, the
  transform of $J_0$ converges at $s=0$, and that of $\sin$ does not.

* **4.11. Two-sided Laplace transform and the Fourier transform.** For
  $f$ locally integrable on $\mathbb R$, the two-sided transform
  $$\mathcal L_{\mathrm{II}}f(s)=\int_{-\infty}^{\infty}f(t)e^{-st}\,dt$$
  is said to converge when $\int_0^\infty$ and $\int_{-\infty}^0$ both converge
  as improper integrals. The first converges in a right half-plane and the
  second in a left half-plane, so the domain of convergence is a vertical
  strip $\sigma_-<\mathrm{Re}\,s<\sigma_+$, together possibly with boundary
  points, and it may be empty (for $f\equiv1$). Convergence at $s_1$ and $s_2$
  with $\mathrm{Re}\,s_1<\mathrm{Re}\,s_2$ implies convergence on
  $\mathrm{Re}\,s_1<\mathrm{Re}\,s<\mathrm{Re}\,s_2$; for $e^{-|t|}$ the strip
  is $-1<\mathrm{Re}\,s<1$. Absolute convergence at $s_0$ implies absolute
  convergence on the whole line $\mathrm{Re}\,s=\mathrm{Re}\,s_0$. If
  $\int_{\mathbb R}e^{-xt}|f(t)|\,dt<\infty$, then on that line
  $$\mathcal L_{\mathrm{II}}f(x+2\pi i\xi)=\mathcal F\bigl[e^{-xt}f(t)\bigr](\xi),
  \qquad\xi\in\mathbb R.$$
  The one-sided transform is $\mathcal Lf=\mathcal L_{\mathrm{II}}
  (f\mathbf 1_{[0,\infty)})$.

* **4.12. Complex (Bromwich) inversion.** Suppose that
  $\int_{\mathbb R}e^{-xt}|f(t)|\,dt<\infty$ for the real number $x$, and let
  $F=\mathcal L_{\mathrm{II}}f$. At every $t$ such that $f$ is of bounded
  variation on a neighbourhood of $t$,
  $$\frac{f(t+)+f(t-)}2=\lim_{T\to\infty}\frac1{2\pi i}\int_{x-iT}^{x+iT}
  e^{ts}F(s)\,ds=\lim_{T\to\infty}\int_{-T}^{T}F(x+2\pi i\xi)\,
  e^{(x+2\pi i\xi)t}\,d\xi.$$
  For the one-sided transform, suppose $\mathcal Lf$ converges absolutely
  at the real point $x_0$. Then for every $x\ge x_0$ this principal value
  integral equals $\frac12(f(t+)+f(t-))$ at each $t>0$ near which $f$ is of
  bounded variation, equals $\frac12f(0+)$ at $t=0$ if $f$ is of bounded
  variation on some $(0,\delta)$, and equals $0$ for every $t<0$; its value
  does not depend on $x$. If moreover $f$ is continuous with piecewise
  continuous derivative and of exponential order, $F$ extends to a function
  meromorphic on $\mathbb C$ with finitely many poles $z_1,\dots,z_n$, and
  $|F(s)|\le M|s|^{-p}$ for some $p>0$ and all large $|s|$, then
  $f(t)=\sum_{k=1}^n\mathrm{Res}_{s=z_k}\bigl(e^{ts}F(s)\bigr)$ for $t>0$.

* **4.13. Inversion of a simply convergent transform.** If $\mathcal Lf$
  converges at a real point $x_0\ge0$, then for every $x>x_0$
  $$\lim_{T\to\infty}\frac1{2\pi i}\int_{x-iT}^{x+iT}e^{ts}\,\frac{F(s)}s\,ds=
  \begin{cases}\int_0^tf(\tau)\,d\tau,&t\ge0,\\ 0,&t<0.\end{cases}$$

* **4.14. Support in a bounded interval.** Let $F=\mathcal Lf$ and $h\ge0$.
  Then $f$ vanishes almost everywhere on $(h,\infty)$ if and only if $F$
  extends to an entire function and there is a constant $C$ such that
  $|F(x+iy)|\le C$ and $|F(-x+iy)|\le Ce^{hx}$ for all $x\ge0$ and
  $y\in\mathbb R$.

* **4.15. Real inversion (Post–Widder).** If $\sigma_c(f)<\infty$, then at
  every Lebesgue point $t>0$ of $f$,
  $$f(t)=\lim_{k\to\infty}\frac{(-1)^k}{k!}\Bigl(\frac kt\Bigr)^{k+1}
  F^{(k)}\Bigl(\frac kt\Bigr).$$
  In particular this holds at every $t>0$ at which $f$ is continuous, and
  the same formula holds for functions with values in a Banach space.

* **4.16. Parseval formula.** If $\int_{\mathbb R}e^{-2xt}|f(t)|^2\,dt<\infty$
  and $\int_{\mathbb R}e^{-xt}|f(t)|\,dt<\infty$, then for
  $F=\mathcal L_{\mathrm{II}}f$,
  $$\int_{-\infty}^{\infty}e^{-2xt}|f(t)|^2\,dt=\int_{-\infty}^{\infty}
  |F(x+2\pi i\xi)|^2\,d\xi.$$
  For the one-sided transform, if $\int_0^\infty e^{-2x_2t}|f(t)|^2\,dt<\infty$,
  then for every $x>x_2$ the Laplace integral converges absolutely on
  $\mathrm{Re}\,s=x$ and $\int_0^\infty e^{-2xt}|f(t)|^2\,dt=
  \int_{\mathbb R}|F(x+2\pi i\xi)|^2\,d\xi$.

## 5. The Laplace transform: Abelian and Tauberian theorems and transform pairs

Abelian theorems pass from the behaviour of $f$ at $0$ or at $\infty$ to the
behaviour of $F=\mathcal Lf$ at $\infty$ or at $0$. Tauberian theorems
reverse the direction under an extra hypothesis on $f$, such as positivity
or a one-sided growth bound. The section then gives the characterizations
of Laplace transforms of bounded functions and of positive measures, and the
standard transform pairs with special functions. Throughout, $f$ is as in
Section 4, $\gamma$ is Euler's constant, $\psi=\Gamma'/\Gamma$, and powers
$s^{\alpha}$, $\sqrt s$, $\log s$ for $\mathrm{Re}\,s>0$ are principal
branches. A sector condition $|\arg s|\le\psi_0$ always has $\psi_0<\pi/2$.

* **5.1. Initial value theorem and Abelian theorem at the origin.** Suppose
  $\mathcal Lf$ converges at some point, and let $A,\lambda\in\mathbb C$ with
  $\mathrm{Re}\,\lambda>-1$. If $t^{-\lambda}f(t)\to A$ as $t\to0+$, then
  $$s^{\lambda+1}F(s)\to A\,\Gamma(\lambda+1)\quad\text{as }|s|\to\infty,\
  |\arg s|\le\psi_0.$$
  For $\lambda=0$: if $f(0+)$ exists, then $sF(s)\to f(0+)$. The converse
  fails: $\mathcal L[(\pi t)^{-1/2}\cos(1/t)](s)=s^{-1/2}e^{-\sqrt{2s}}
  \cos\sqrt{2s}$, so $sF(s)\to0$ as $s\to+\infty$, while $f(0+)$ does not
  exist. Combined with 4.9(b): if $f$ satisfies the hypotheses there and
  $f^{(n)}(0+)$ exists, then, applying the above to $f^{(n)}$,
  $$s^{n+1}F(s)-\sum_{k=0}^{n-1}s^{n-k}f^{(k)}(0+)\to f^{(n)}(0+)\qquad
  \text{as }|s|\to\infty,\ |\arg s|\le\psi_0.$$

* **5.2. Logarithmic Abelian theorem.** Let $f$ be real-valued and
  continuous on some $(0,\delta)$, let $\mathcal Lf$ converge at some point,
  and let $\lambda>-1$ and $A\ne0$ be real. If
  $f(t)\sim-A\,t^{\lambda}\log t$ as $t\to0+$, then
  $$F(s)\sim A\,\frac{\Gamma(\lambda+1)}{s^{\lambda+1}}
  \bigl(\log s-\psi(\lambda+1)\bigr)\qquad\text{as real }s\to+\infty.$$

* **5.3. Watson's lemma.** Suppose $\mathcal Lf$ converges at some point,
  and let $\lambda_0,\lambda_1,\dots$ be complex numbers with
  $-1<\mathrm{Re}\,\lambda_0<\mathrm{Re}\,\lambda_1<\cdots$. If $f$ has the
  asymptotic expansion
  $f(t)\sim\sum_{\nu\ge0}c_\nu t^{\lambda_\nu}$ as $t\to0+$, meaning that
  $f(t)-\sum_{\nu=0}^{N}c_\nu t^{\lambda_\nu}=o(t^{\mathrm{Re}\,\lambda_N})$ for
  every $N$, then
  $$F(s)\sim\sum_{\nu\ge0}c_\nu\,\frac{\Gamma(\lambda_\nu+1)}{s^{\lambda_\nu+1}}
  \qquad\text{as }|s|\to\infty,\ |\arg s|\le\psi_0,$$
  in the same sense, with remainder $o(|s|^{-\mathrm{Re}\,\lambda_N-1})$. In the
  common case $\lambda_\nu=\alpha+\nu$ with $\alpha>-1$ and
  $|f(t)|\le Ke^{at}$ for large $t$, this is the term-by-term transform of
  the expansion of $f$ at $0$. A convergent power series of $f$ near $0$
  gives in general only an asymptotic, not a convergent, expansion of $F$.

* **5.4. Abelian theorem at infinity and final value theorem.** Let
  $A,\lambda\in\mathbb C$ with $\mathrm{Re}\,\lambda>-1$. If
  $t^{-\lambda}f(t)\to A$ as $t\to\infty$, then $\mathcal Lf$ converges for
  $\mathrm{Re}\,s>0$ and
  $$s^{\lambda+1}F(s)\to A\,\Gamma(\lambda+1)\quad\text{as }s\to0,\
  |\arg s|\le\psi_0.$$
  In particular, if $f(t)\to A$ as $t\to\infty$, then $sF(s)\to A$ as $s\to0$
  in such a sector. More generally, if the Cesàro mean
  $t^{-1}\int_0^tf$ tends to $A$, then $\sigma_c\le0$ and $sF(s)\to A$ as
  real $s\downarrow0$; and if $\int_0^\infty f(t)\,dt$ converges, then
  $F(s)\to\int_0^\infty f$ as real $s\downarrow0$. The converse fails without
  further hypotheses: for $f=\sin$, $sF(s)=s/(s^2+1)\to0$ while $f(t)$ has
  no limit.

* **5.5. Tauberian theorem of Hardy and Littlewood.** Suppose that
  $|tf(t)|\le M$ for almost every $t\ge\tau$, for some constants $M,\tau$.
  Then $\mathcal Lf$ converges for $\mathrm{Re}\,s>0$, and if
  $\lim_{s\downarrow0}F(s)=A$ along real $s$, then the improper integral
  $\int_0^\infty f(t)\,dt$ converges and equals $A$.

* **5.6. Karamata's Tauberian theorem.** Let $g\ge0$ be integrable on every
  $(0,T)$, suppose $\int_0^\infty e^{-\lambda t}g(t)\,dt$ converges for every
  $\lambda>0$, and let $\rho>0$ and $A\ge0$. If
  $$\lambda^{\rho}\int_0^\infty e^{-\lambda t}g(t)\,dt\to A\qquad
  \text{as }\lambda\downarrow0,$$
  then $t^{-\rho}\int_0^tg(\tau)\,d\tau\to A/\Gamma(\rho+1)$ as $t\to\infty$.
  In Cesàro form (ABHN's statement), it gives: if $f\ge0$, $\beta>-1$ and
  $\frac{\lambda^{\beta+1}}{\Gamma(\beta+1)}\int_0^\infty e^{-\lambda t}t^{\beta}
  f(t)\,dt\to f_\infty$, then $t^{-1}\int_0^tf\to f_\infty$.

* **5.7. Asymptotics of the original from the leading singularity.** Let
  $\alpha_0\in\mathbb C$, $\pi/2<\psi\le\pi$, and let $F$ be holomorphic on
  $\{s\ne\alpha_0:|\arg(s-\alpha_0)|\le\psi\}$ and tend to $0$ as
  $|s|\to\infty$ there, uniformly in $\arg(s-\alpha_0)$. Let
  $f(t)=\frac1{2\pi i}\int_{a-i\infty}^{a+i\infty}e^{ts}F(s)\,ds$ for $t>T$,
  with $a>\mathrm{Re}\,\alpha_0$. If
  $F(s)\sim\sum_{\nu\ge0}c_\nu(s-\alpha_0)^{\lambda_\nu}$ as $s\to\alpha_0$ in
  that sector, with $\mathrm{Re}\,\lambda_0<\mathrm{Re}\,\lambda_1<\cdots$,
  then
  $$f(t)\sim e^{\alpha_0t}\sum_{\nu\ge0}\frac{c_\nu}{\Gamma(-\lambda_\nu)}\,
  t^{-\lambda_\nu-1}\qquad\text{as }t\to+\infty,$$
  where $1/\Gamma(-\lambda_\nu)=0$ when $\lambda_\nu\in\{0,1,2,\dots\}$. The
  expansion holds also as $t\to\infty$ in the sector
  $|\arg t|\le\psi-\pi/2-\delta$, $\delta>0$.

* **5.8. Completely monotone functions (Bernstein).** A function
  $r\colon(0,\infty)\to\mathbb R$ is **completely monotone** if it is
  infinitely differentiable and $(-1)^nr^{(n)}(\lambda)\ge0$ for all $n\ge0$
  and $\lambda>0$. Then $r$ is completely monotone if and only if there is a
  positive Borel measure $\mu$ on $[0,\infty)$ such that
  $r(\lambda)=\int_{[0,\infty)}e^{-\lambda t}\,d\mu(t)$ for all $\lambda>0$,
  and $\mu$ is then unique. In particular, if $f\ge0$, then $\mathcal Lf$
  restricted to real $x>\sigma_c$ is completely monotone; unless $f=0$
  almost everywhere, $\mathcal Lf(x)>0$ there and $\log\mathcal Lf(x)$ is
  convex there.

* **5.9. Laplace transforms of bounded functions (Widder).** For
  $r\in C^\infty((0,\infty))$ put
  $$\|r\|_W=\sup_{\lambda>0,\ k\ge0}\frac{\lambda^{k+1}}{k!}\,
  |r^{(k)}(\lambda)|.$$
  Then $r=\mathcal Lf$ on $(0,\infty)$ for some $f\in L^\infty(0,\infty)$ if
  and only if $\|r\|_W<\infty$, and then $\|f\|_\infty=\|r\|_W$. For
  functions with values in a Banach space $X$ (Laplace integral as an
  improper Bochner integral), the half-plane of convergence (4.1),
  holomorphy and the derivative formula (4.4), uniqueness (4.7) and the
  Post–Widder formula (4.15) remain valid, and this characterization
  holds for all such $r$ if and only if $X$ has the Radon–Nikodym property;
  for every $X$, $\|\cdot\|_W$-bounded smooth
  functions are exactly the Laplace–Stieltjes transforms
  $\int_0^\infty e^{-\lambda t}\,d\Phi(t)$ of Lipschitz functions $\Phi$ with
  $\Phi(0)=0$.

* **5.10. Periodic functions.** If $f$ is periodic with period $T>0$, then
  for $\mathrm{Re}\,s>0$
  $$F(s)=\frac1{1-e^{-sT}}\int_0^Te^{-st}f(t)\,dt.$$

* **5.11. Powers, exponentials and trigonometric functions.** For
  $\nu\in\mathbb C$ with $\mathrm{Re}\,\nu>-1$ and $a\in\mathbb C$,
  $$\mathcal L[t^{\nu}](s)=\frac{\Gamma(\nu+1)}{s^{\nu+1}}\ (\mathrm{Re}\,s>0),
  \qquad\mathcal L[t^{\nu}e^{at}](s)=\frac{\Gamma(\nu+1)}{(s-a)^{\nu+1}}\
  (\mathrm{Re}\,s>\mathrm{Re}\,a).$$
  In particular $\mathcal L[t^n](s)=n!/s^{n+1}$, $\mathcal L[e^{at}](s)=
  1/(s-a)$, and $\mathcal L[t^{-1/2}](s)=\sqrt{\pi/s}$. For
  $\mathrm{Re}\,s>|\mathrm{Im}\,a|$,
  $$\mathcal L[\sin at](s)=\frac a{s^2+a^2},\qquad
  \mathcal L[\cos at](s)=\frac s{s^2+a^2},$$
  and for $\mathrm{Re}\,s>|\mathrm{Re}\,a|$,
  $\mathcal L[\sinh at](s)=a/(s^2-a^2)$ and $\mathcal L[\cosh at](s)=
  s/(s^2-a^2)$.

* **5.12. Logarithms.** For $\mathrm{Re}\,s>0$,
  $$\mathcal L[\log t](s)=-\frac{\gamma+\log s}{s},$$
  and more generally, for $\mathrm{Re}\,\nu>-1$,
  $$\mathcal L[t^{\nu}\log t](s)=\frac{\Gamma(\nu+1)}{s^{\nu+1}}
  \bigl(\psi(\nu+1)-\log s\bigr).$$

* **5.13. Bessel functions of argument $at$.** Let $a>0$ and
  $\mathrm{Re}\,s>0$, and let $\sqrt{s^2+a^2}$ be the principal branch, which
  has positive real part there. Then
  $$\mathcal L[J_0(at)](s)=\frac1{\sqrt{s^2+a^2}},\qquad
  \mathcal L[J_\nu(at)](s)=\frac{\bigl(\sqrt{s^2+a^2}-s\bigr)^{\nu}}
  {a^{\nu}\sqrt{s^2+a^2}}=\frac{a^{\nu}}{\sqrt{s^2+a^2}\,
  \bigl(s+\sqrt{s^2+a^2}\bigr)^{\nu}}\quad(\mathrm{Re}\,\nu>-1),$$
  $$\mathcal L\Bigl[\frac{J_\nu(at)}t\Bigr](s)=\frac{\bigl(\sqrt{s^2+a^2}-s
  \bigr)^{\nu}}{\nu\,a^{\nu}}\quad(\mathrm{Re}\,\nu>0),\qquad
  \mathcal L\bigl[t^{\nu}J_\nu(at)\bigr](s)=\frac{2^{\nu}a^{\nu}\,
  \Gamma(\nu+\frac12)}{\sqrt\pi\,(s^2+a^2)^{\nu+1/2}}\quad
  (\mathrm{Re}\,\nu>-\tfrac12).$$
  The transform of $J_0$ converges absolutely for $\mathrm{Re}\,s>0$ and
  conditionally at $s=0$, and the convolution theorem gives
  $\int_0^tJ_0(\tau)J_0(t-\tau)\,d\tau=\sin t$.

* **5.14. Bessel functions of argument $a\sqrt t$.** For $a>0$,
  $\mathrm{Re}\,\nu>-1$ and $\mathrm{Re}\,s>0$,
  $$\mathcal L\bigl[t^{\nu/2}J_\nu(a\sqrt t)\bigr](s)=\Bigl(\frac a2\Bigr)^{\nu}
  \frac{e^{-a^2/(4s)}}{s^{\nu+1}},\qquad\text{in particular}\qquad
  \mathcal L\bigl[J_0(a\sqrt t)\bigr](s)=\frac{e^{-a^2/(4s)}}s.$$

* **5.15. Heat-kernel pairs and the complementary error function.** For
  $\mathrm{Re}\,s>0$,
  $$\mathcal L\Bigl[\frac a{2\sqrt\pi\,t^{3/2}}e^{-a^2/(4t)}\Bigr](s)=
  e^{-a\sqrt s}\quad(a>0),\qquad
  \mathcal L\Bigl[\frac1{\sqrt{\pi t}}e^{-a^2/(4t)}\Bigr](s)=
  \frac{e^{-a\sqrt s}}{\sqrt s}\quad(a\ge0),$$
  $$\mathcal L\Bigl[\mathrm{erfc}\,\frac a{2\sqrt t}\Bigr](s)=
  \frac{e^{-a\sqrt s}}s\quad(a\ge0).$$
  Writing $\psi_a(t)=a(2\sqrt\pi)^{-1}t^{-3/2}e^{-a^2/(4t)}$, the first pair and
  the convolution theorem give $\psi_a*\psi_b=\psi_{a+b}$ for $a,b>0$.

* **5.16. Laguerre polynomials.** For the Laguerre polynomial
  $L_n(t)=\frac{e^t}{n!}\frac{d^n}{dt^n}\bigl(t^ne^{-t}\bigr)$ and
  $\mathrm{Re}\,s>0$,
  $$\mathcal L[L_n](s)=\frac1s\Bigl(1-\frac1s\Bigr)^n=\frac{(s-1)^n}{s^{n+1}}.$$

## 6. The Mellin transform

In this section $f$ is a complex-valued measurable function on
$(0,\infty)$ and $\mathcal Mf(s)=F(s)=\int_0^\infty f(x)\,x^{s-1}\,dx$, with
$s=\sigma+i\tau$. For $c\in\mathbb R$ let $X_c$ be the space of $f$ with
$\|f\|_{X_c}=\int_0^\infty|f(x)|\,x^{c-1}\,dx<\infty$, and for an open
interval $(a,b)$ let $X_{(a,b)}=\bigcap_{a<c<b}X_c$. The **Mellin
convolution** of $f$ and $g$ is
$$(f\star g)(x)=\int_0^\infty f\Bigl(\frac xu\Bigr)g(u)\,\frac{du}u,$$
whenever the integral exists. The statements cover the strip of
analyticity, the operational rules, inversion, uniqueness, the convolution
and Parseval theorems, the $L^2$ theory, the relation with other
transforms, the standard transform pairs with gamma, Bessel and zeta
functions, Ramanujan's master theorem, and the Mellin–Poisson summation
and exponential sampling formulas of Mellin analysis.

* **6.1. Definition and fundamental strip.** If $f\in X_c$, the integral
  defining $\mathcal Mf(c+i\tau)$ converges absolutely for every real
  $\tau$, and $|\mathcal Mf(c+i\tau)|\le\|f\|_{X_c}$. The set of
  $\sigma$ with $f\in X_\sigma$ is an interval. If $f\in X_{(a,b)}$,
  $\mathcal Mf$ is defined on the open **fundamental strip**
  $a<\mathrm{Re}\,s<b$ and is bounded on each closed substrip
  $\alpha\le\mathrm{Re}\,s\le\beta$, $a<\alpha<\beta<b$, by
  $\|f\|_{X_\alpha}+\|f\|_{X_\beta}$. If $f$ is locally integrable on
  $(0,\infty)$ and, for every $\varepsilon>0$,
  $f(x)=O(x^{-a-\varepsilon})$ as $x\to0^+$ and $f(x)=O(x^{-b+\varepsilon})$
  as $x\to\infty$ with $a<b$, then $f\in X_{(a,b)}$. Absolute convergence
  in the open strip does not extend to its boundary in general: for
  $f(x)=e^{-x}$ the strip is $\mathrm{Re}\,s>0$, and the integral diverges
  on the whole line $\mathrm{Re}\,s=0$.

* **6.2. Relation with the two-sided Laplace and Fourier transforms.** With
  $x=e^{-u}$,
  $$\mathcal Mf(s)=\int_{-\infty}^{\infty}f(e^{-u})\,e^{-su}\,du,$$
  so the Mellin transform of $f$ is the two-sided Laplace transform of
  $u\mapsto f(e^{-u})$, with the same strip of absolute convergence. For
  fixed $\sigma$ with $f\in X_\sigma$, put $g_\sigma(u)=e^{-\sigma u}
  f(e^{-u})$; then $g_\sigma\in L^1(\mathbb R)$,
  $\|g_\sigma\|_{L^1}=\|f\|_{X_\sigma}$, and
  $$\mathcal Mf(\sigma+2\pi i\xi)=\hat g_\sigma(\xi),\qquad\xi\in\mathbb R,$$
  the Fourier transform being normalized as in the preamble.

* **6.3. Analyticity and decay in the strip.** If $f\in X_{(a,b)}$, then
  $\mathcal Mf$ is holomorphic in $a<\mathrm{Re}\,s<b$; for every
  $r\ge1$ the function $f(x)(\log x)^r$ lies in $X_{(a,b)}$ and
  $$\frac{d^r}{ds^r}\mathcal Mf(s)=\int_0^\infty f(x)(\log x)^r
  x^{s-1}\,dx.$$
  On a single line the transform is continuous, and the Mellin form of the
  Riemann–Lebesgue lemma holds: if $f\in X_c$, then
  $\mathcal Mf(c+i\tau)\to0$ as $|\tau|\to\infty$, uniformly in $c$ on
  compact subintervals of $(a,b)$ when $f\in X_{(a,b)}$. If moreover $f$
  extends holomorphically to the sector $-\alpha<\arg x<\beta$, with
  $0<\alpha,\beta\le\pi$, and the bounds of item 6.1 hold uniformly in every
  closed subsector, then for every $\varepsilon>0$, uniformly in closed
  substrips,
  $$\mathcal Mf(\sigma+i\tau)=O\bigl(e^{-(\beta-\varepsilon)\tau}\bigr)
  \ (\tau\to+\infty),\qquad \mathcal Mf(\sigma+i\tau)=O\bigl(
  e^{(\alpha-\varepsilon)\tau}\bigr)\ (\tau\to-\infty).$$
  For example $\mathcal M[e^{-x}](s)=\Gamma(s)$ decays like
  $e^{-\pi|\tau|/2}$ and $\mathcal M[(1+x)^{-1}](s)=\pi/\sin\pi s$ like
  $e^{-\pi|\tau|}$.

* **6.4. Operational rules.** Let $f\in X_{(a,b)}$ with transform $F$.
  Then, each identity holding on the strip indicated:
  - $\mathcal M[f(\lambda x)](s)=\lambda^{-s}F(s)$ for $\lambda>0$, on
    $a<\mathrm{Re}\,s<b$;
  - $\mathcal M[x^{\mu}f(x)](s)=F(s+\mu)$ for $\mu\in\mathbb C$, on
    $a-\mathrm{Re}\,\mu<\mathrm{Re}\,s<b-\mathrm{Re}\,\mu$;
  - $\mathcal M[f(x^{\alpha})](s)=\alpha^{-1}F(s/\alpha)$ for $\alpha>0$, on
    $\alpha a<\mathrm{Re}\,s<\alpha b$, and
    $\mathcal M[f(x^{-\alpha})](s)=\alpha^{-1}F(-s/\alpha)$ on
    $-\alpha b<\mathrm{Re}\,s<-\alpha a$; in particular
    $\mathcal M[x^{-1}f(x^{-1})](s)=F(1-s)$ on $1-b<\mathrm{Re}\,s<1-a$;
  - $\mathcal M[(\log x)^rf(x)](s)=F^{(r)}(s)$ for $r=1,2,\dots$;
  - if $a<\sigma<b$, $f$ is locally absolutely continuous,
    $xf'(x)\in X_\sigma$ and
    $x^{\sigma}f(x)\to0$ as $x\to0^+$ and as $x\to\infty$, then
    $\mathcal M[xf'(x)](\sigma+i\tau)=-(\sigma+i\tau)F(\sigma+i\tau)$;
    iterating, $\mathcal M[(x\,d/dx)^nf](s)=(-s)^nF(s)$, and
    $\mathcal M[f^{(n)}](s)=(-1)^n(s-1)(s-2)\cdots(s-n)\,F(s-n)$ when the
    boundary terms $x^{s-k-1}f^{(n-k-1)}(x)$, $k=0,\dots,n-1$, vanish at
    $0$ and at $\infty$;
  - if $\sigma<0$ and $f\in X_{\sigma+1}$, then
    $\mathcal M\bigl[\int_0^xf(t)\,dt\bigr](\sigma+i\tau)=
    -F(\sigma+1+i\tau)/(\sigma+i\tau)$.

* **6.5. Mellin translation and Mellin derivative.** For $c\in\mathbb R$
  and $h>0$ the **Mellin translation** is
  $(\tau^c_hf)(x)=h^cf(hx)$, and for $f\in X_c$,
  $\mathcal M[\tau^c_hf](c+i\tau)=h^{-i\tau}\mathcal Mf(c+i\tau)$. The
  **Mellin derivative** is $\Theta_cf(x)=xf'(x)+cf(x)$, with
  $\Theta_c^r=\Theta_c\Theta_c^{r-1}$. Let $W^{r,1}_c$ be the space of
  $f\in X_c$ that agree almost everywhere with a $g\in C^{r-1}(0,\infty)$
  whose derivative $g^{(r-1)}$ is locally absolutely continuous and for
  which $\Theta_c^rg\in X_c$. For $f\in W^{r,1}_c$,
  $$\mathcal M[\Theta_c^rf](c+i\tau)=(-i\tau)^r\,\mathcal Mf(c+i\tau),
  \qquad\tau\in\mathbb R.$$
  If $f\in W^{r,1}_c$ for every $c$ in $[a,b]$, then for $a<c,\nu<b$,
  $\mathcal M[\Theta_c^rf](\nu+i\tau)=(c-\nu-i\tau)^r\mathcal Mf(\nu+i\tau)$.

* **6.6. Inversion and uniqueness.** Let $f\in X_c$ and suppose that
  $\tau\mapsto\mathcal Mf(c+i\tau)$ is integrable on $\mathbb R$. Then
  $$f(x)=\frac1{2\pi}\int_{-\infty}^{\infty}\mathcal Mf(c+i\tau)\,
  x^{-c-i\tau}\,d\tau=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}F(s)\,
  x^{-s}\,ds$$
  for almost every $x>0$, and for every $x>0$ if $f$ is continuous. If
  $f\in X_{(a,b)}$ and $\mathcal Mf$ is integrable on every vertical line
  of the strip, the right-hand side does not depend on $c\in(a,b)$. If
  instead $f\in X_c$ is of bounded variation in a neighbourhood of
  $x_0>0$, then
  $$\tfrac12\bigl(f(x_0+0)+f(x_0-0)\bigr)=\lim_{T\to\infty}\frac1{2\pi i}
  \int_{c-iT}^{c+iT}F(s)\,x_0^{-s}\,ds.$$
  Uniqueness: if $f,g\in X_c$ and $\mathcal Mf=\mathcal Mg$ on the line
  $\mathrm{Re}\,s=c$, then $f=g$ almost everywhere; if $f,g\in X_{(a,b)}$
  and the transforms agree on a set with an accumulation point in the open
  strip, then $f=g$ almost everywhere. The integrability hypothesis is
  essential: for $f=\mathbf 1_{[1,2]}$, $\mathcal Mf(s)=(2^s-1)/s$ is not
  integrable on any vertical line.

* **6.7. Mellin's inversion theorem for the transform side.** Let $F$ be
  holomorphic in $a<\mathrm{Re}\,s<b$, let $F(\sigma+i\tau)\to0$ as
  $|\tau|\to\infty$ uniformly in every closed substrip, and let
  $\int_{-\infty}^\infty|F(\sigma+i\tau)|\,d\tau<\infty$ for every
  $\sigma\in(a,b)$. Then
  $$f(x)=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}F(s)\,x^{-s}\,ds,\qquad
  x>0,$$
  is independent of $c\in(a,b)$, and $\mathcal Mf(s)=F(s)$ for
  $a<\mathrm{Re}\,s<b$. A sufficient condition is $|F(s)|\le K|s|^{-2}$
  in the strip, in which case $f$ is continuous on $(0,\infty)$. A
  function holomorphic in several disjoint strips has in general a
  different inverse transform for each strip; for instance
  $\Gamma(s)$ on $-N<\mathrm{Re}\,s<-N+1$, $N\ge1$, is the transform of
  $e^{-x}-\sum_{k=0}^{N-1}(-x)^k/k!$.

* **6.8. Convolution theorem.** If $f,g\in X_c$, then $f\star g\in X_c$
  and $\mathcal M[f\star g](c+i\tau)=\mathcal Mf(c+i\tau)\,
  \mathcal Mg(c+i\tau)$. If in addition $\mathcal Mf(c+i\cdot)$ is
  integrable, then for every $x>0$
  $$(f\star g)(x)=\frac1{2\pi}\int_{-\infty}^\infty\mathcal Mf(c+i\tau)\,
  \mathcal Mg(c+i\tau)\,x^{-c-i\tau}\,d\tau.$$
  For the product kernel, if $h(x)=\int_0^\infty f(t)g(xt)\,dt$ and the
  double integral $\int_0^\infty\int_0^\infty|f(t)g(xt)|\,x^{\sigma-1}
  \,dt\,dx$ is finite, then $\mathcal Mh(s)=\mathcal Mf(1-s)\,\mathcal Mg(s)$
  on $\mathrm{Re}\,s=\sigma$. For example, the Mellin convolution of
  $f(t)=t^{\alpha}e^{-t}$ and $g(t)=e^{-1/t}$ has transform
  $\Gamma(s+\alpha)\Gamma(-s)$ on $-\mathrm{Re}\,\alpha<\mathrm{Re}\,s<0$, and
  inversion gives $\int_0^\infty t^{\alpha-1}e^{-t-t/x}\,dt=\Gamma(\alpha)
  (1+1/x)^{-\alpha}$ for $\mathrm{Re}\,\alpha>0$, $x>0$.

* **6.9. Mellin–Parseval formula.** Let $F=\mathcal Mf$, $G=\mathcal Mg$
  and suppose that $x^{c-1}g(x)\in L^1(0,\infty)$, that $f\in X_{1-c}$ and
  that $\tau\mapsto F(1-c-i\tau)$ is integrable. Then
  $$\int_0^\infty f(x)g(x)\,dx=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}
  F(1-s)\,G(s)\,ds.$$
  Under the analogous hypotheses,
  $$\mathcal M[fg](z)=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}
  F(s)\,G(z-s)\,ds,\qquad
  \int_0^\infty f(\lambda x)g(\mu x)\,dx=\frac1{2\pi i}
  \int_{c-i\infty}^{c+i\infty}F(s)G(1-s)\lambda^{-s}\mu^{s-1}\,ds$$
  for $\lambda,\mu>0$.

* **6.10. Mellin–Plancherel theorem.** Let $c\in\mathbb R$ and
  $X^2_c=L^2\bigl((0,\infty),x^{2c-1}dx\bigr)$. If $f\in X_c\cap X^2_c$,
  then
  $$\int_0^\infty|f(x)|^2x^{2c-1}\,dx=\frac1{2\pi}\int_{-\infty}^\infty
  |\mathcal Mf(c+i\tau)|^2\,d\tau.$$
  For $f\in X^2_c$ the transform on the line is defined as the
  $L^2(\mathbb R)$ limit
  $\mathcal Mf(c+i\tau)=\lim_{\rho\to\infty}\int_{1/\rho}^{\rho}f(x)
  x^{c+i\tau-1}\,dx$; it agrees with the Lebesgue integral on
  $X_c\cap X^2_c$. The map $f\mapsto(2\pi)^{-1/2}\mathcal Mf(c+i\,\cdot)$ is
  a unitary isomorphism of $X^2_c$ onto $L^2(\mathbb R)$, so that
  $\int_0^\infty f\bar g\,x^{2c-1}dx=(2\pi)^{-1}\int_{\mathbb R}
  \mathcal Mf(c+i\tau)\overline{\mathcal Mg(c+i\tau)}\,d\tau$, with inverse
  $f(x)=\lim_{\rho\to\infty}(2\pi)^{-1}\int_{-\rho}^{\rho}
  \mathcal Mf(c+i\tau)x^{-c-i\tau}\,d\tau$ in $X^2_c$. The case
  $c=\frac12$ makes the Mellin transform on the critical line a unitary
  map (up to the factor $(2\pi)^{-1/2}$) of $L^2(0,\infty)$ onto
  $L^2(\mathbb R)$. If $f\in X^2_c$ and $g\in X_c$, then $f\star g\in X^2_c$
  and the convolution theorem holds almost everywhere on the line.

* **6.11. Relations with other transforms.** Let $\sigma$ be such that the
  double integrals below converge absolutely, or more generally such that
  the interchange of integrations is justified. Then, with
  $F=\mathcal Mf$,
  - Laplace: $\mathcal M\bigl[\int_0^\infty e^{-xt}f(t)\,dt\bigr](s)=
    \Gamma(s)F(1-s)$; absolute convergence holds when $\sigma>0$ and
    $f\in X_{1-\sigma}$;
  - cosine and sine kernels: $\mathcal M\bigl[\int_0^\infty\cos(xt)f(t)\,dt
    \bigr](s)=\Gamma(s)\cos(\tfrac12\pi s)F(1-s)$ and the same with
    $\sin$ in both places, for $0<\sigma<1$;
  - Hankel: $\mathcal M\bigl[\int_0^\infty\sqrt{xt}\,J_\nu(xt)f(t)\,dt
    \bigr](s)=2^{s-1/2}\,\dfrac{\Gamma(\frac{2\nu+2s+1}4)}
    {\Gamma(\frac{2\nu-2s+3}4)}\,F(1-s)$;
  - Stieltjes: $\mathcal M\bigl[\int_0^\infty(x+t)^{-\rho}f(t)\,dt\bigr](s)
    =B(s,\rho-s)\,F(s-\rho+1)$, absolutely convergent for
    $0<\sigma<\mathrm{Re}\,\rho$ and $f\in X_{\sigma-\mathrm{Re}\rho+1}$;
  - one-sided Hilbert: for
    $Qf(x)=\mathrm{p.v.}\int_0^\infty f(t)\,(t-x)^{-1}\,dt$,
    $\mathcal M[Qf](s)=\pi\cot(\pi s)\,F(s)$ for $0<\sigma<1$.

* **6.12. Elementary pairs.** With $F(s)=\mathcal Mf(s)$ and the strip
  given in brackets:
  - $e^{-x}\mapsto\Gamma(s)$ [$\mathrm{Re}\,s>0$], and more generally
    $e^{-px}\mapsto p^{-s}\Gamma(s)$ [$\mathrm{Re}\,p>0$, $\mathrm{Re}\,s>0$];
  - $e^{-x}-\sum_{k=0}^{n-1}(-x)^k/k!\mapsto\Gamma(s)$
    [$-n<\mathrm{Re}\,s<1-n$, $n\ge1$]; in particular $e^{-x}-1\mapsto
    \Gamma(s)$ on $-1<\mathrm{Re}\,s<0$, so that the integral continues
    the Euler integral across the pole at $0$;
  - $e^{-\pi x^2}\mapsto\frac12\pi^{-s/2}\Gamma(\frac s2)$ [$\mathrm{Re}\,s>0$];
  - $e^{ix}\mapsto e^{i\pi s/2}\Gamma(s)$, $\cos x\mapsto\Gamma(s)
    \cos\frac{\pi s}2$, $\sin x\mapsto\Gamma(s)\sin\frac{\pi s}2$
    [$0<\mathrm{Re}\,s<1$, improper integrals at $\infty$; for $\sin x$ the
    strip extends to $-1<\mathrm{Re}\,s<1$];
  - $(1+x)^{-a}\mapsto\Gamma(s)\Gamma(a-s)/\Gamma(a)=B(s,a-s)$
    [$0<\mathrm{Re}\,s<\mathrm{Re}\,a$]; in particular
    $(1+x)^{-1}\mapsto\pi/\sin\pi s$ [$0<\mathrm{Re}\,s<1$];
  - $(1-x)^{-1}\mapsto\pi\cot\pi s$ [$0<\mathrm{Re}\,s<1$, principal value
    at $x=1$], $\log(1+x)\mapsto\pi/(s\sin\pi s)$ and
    $\log|1-x|\mapsto\pi/(s\tan\pi s)$ [$-1<\mathrm{Re}\,s<0$];
  - $\mathbf 1_{(0,1)}(x)(1-x)^{a}\mapsto\Gamma(a+1)\Gamma(s)/\Gamma(s+a+1)$
    [$\mathrm{Re}\,a>-1$, $\mathrm{Re}\,s>0$], and
    $\mathbf 1_{(0,1)}(x)(\log x)^n\mapsto(-1)^nn!\,s^{-n-1}$
    [$\mathrm{Re}\,s>0$].

* **6.13. Bessel-function pairs.** For $a>0$:
  - (Weber) $J_\nu(ax)\mapsto\dfrac{2^{s-1}}{a^s}\,
    \dfrac{\Gamma(\frac{\nu+s}2)}{\Gamma(\frac{\nu-s}2+1)}$ on
    $-\mathrm{Re}\,\nu<\mathrm{Re}\,s<\frac32$; the integral converges
    absolutely for $\mathrm{Re}\,s<\frac12$ and as an improper integral at
    $\infty$ for $\frac12\le\mathrm{Re}\,s<\frac32$; the right-hand side
    vanishes where $\frac{\nu-s}2+1$ is a non-positive integer;
  - $x^{-\nu/2}J_\nu(2\sqrt x)\mapsto\Gamma(s)/\Gamma(1+\nu-s)$ on
    $0<\mathrm{Re}\,s<\frac12\mathrm{Re}\,\nu+\frac34$;
  - $K_\nu(ax)\mapsto2^{s-2}a^{-s}\,\Gamma(\frac{s-\nu}2)\,
    \Gamma(\frac{s+\nu}2)$ on $\mathrm{Re}\,s>|\mathrm{Re}\,\nu|$, and
    $2K_0(2\sqrt x)\mapsto\Gamma(s)^2$ on $\mathrm{Re}\,s>0$.

* **6.14. Dirichlet series, zeta function and theta function.** If
  $f\in X_{(a,b)}$ with $b>1$, then for $\max(1,a)<\mathrm{Re}\,s<b$
  $$\mathcal M\Bigl[\sum_{n=1}^\infty f(nx)\Bigr](s)=\zeta(s)F(s),\qquad
  \mathcal M\Bigl[\sum_{n=1}^\infty(-1)^{n-1}f(nx)\Bigr](s)=
  (1-2^{1-s})\zeta(s)F(s).$$
  If moreover $f$ is of bounded variation on $(0,\infty)$,
  $f(x)=f(0^+)+O(x^\alpha)$ as $x\to0^+$ with $\alpha>0$ and
  $f(x)=O(x^{-b})$ as $x\to\infty$, then (Müntz)
  $$\zeta(s)F(s)=\int_0^\infty x^{s-1}\Bigl(\sum_{n\ge1}f(nx)-
  \frac{F(1)}x\Bigr)dx,\qquad0<\mathrm{Re}\,s<1.$$
  Consequently:
  - $1/(e^x-1)\mapsto\Gamma(s)\zeta(s)$ [$\mathrm{Re}\,s>1$],
    $1/(e^x-1)-1/x\mapsto\Gamma(s)\zeta(s)$ [$0<\mathrm{Re}\,s<1$] and
    $1/(e^x-1)-1/x+\frac12\mapsto\Gamma(s)\zeta(s)$ [$-1<\mathrm{Re}\,s<0$];
  - $1/(e^x+1)\mapsto(1-2^{1-s})\Gamma(s)\zeta(s)$ [$\mathrm{Re}\,s>0$];
  - with $\psi(x)=\sum_{n\ge1}e^{-\pi n^2x}$,
    $\int_0^\infty x^{s/2-1}\psi(x)\,dx=\pi^{-s/2}\Gamma(\frac s2)\zeta(s)$
    for $\mathrm{Re}\,s>1$, and $\theta(x)=1+2\psi(x)$ satisfies the
    Poisson–Jacobi transformation $\theta(1/x)=\sqrt x\,\theta(x)$, $x>0$.
    Together these give the meromorphic continuation of
    $\xi(s)=\pi^{-s/2}\Gamma(\frac s2)\zeta(s)$ with simple poles only at
    $s=0,1$, and $\xi(s)=\xi(1-s)$; equivalently
    $\zeta(s)=2^s\pi^{s-1}\sin(\frac{\pi s}2)\Gamma(1-s)\zeta(1-s)$.

* **6.15. Ramanujan's master theorem.** Let $\varphi$ be holomorphic in a
  half-plane $\mathrm{Re}\,z\ge-\delta$ with $0<\delta<1$, and let
  $|\varphi(u+iw)|\le Ce^{Pu+A|w|}$ there, with $A<\pi$. Then
  $f(x)=\sum_{k\ge0}(-x)^k\varphi(k)$ converges for $0<x<e^{-P}$, extends
  analytically to $(0,\infty)$, and for $0<\mathrm{Re}\,s<\delta$
  $$\int_0^\infty x^{s-1}f(x)\,dx=\frac{\pi}{\sin\pi s}\,\varphi(-s).$$
  Equivalently, if $f(x)=\sum_k\psi(k)(-x)^k/k!$ with
  $\varphi(z)=\psi(z)/\Gamma(z+1)$ as above, the transform is
  $\Gamma(s)\psi(-s)$. The choice $\varphi(z)=1/\Gamma(z+1)$ gives
  $e^{-x}\mapsto\Gamma(s)$. The growth hypothesis cannot be dropped: for
  $\varphi(z)=\sin\pi z$ the series vanishes identically while the
  right-hand side equals $-\pi$.

* **6.16. Mellin–Poisson summation and exponential sampling.** Let
  $f\in W^{1,1}_c\cap C(0,\infty)$ (item 6.5) and $T>0$, and suppose that
  $\sum_{k\in\mathbb Z}|\mathcal Mf(c+2\pi iTk)|<\infty$. Then
  $$\sum_{k\in\mathbb Z}f(e^{k/T})\,e^{kc/T}=T\sum_{k\in\mathbb Z}
  \mathcal Mf(c+2\pi iTk),$$
  both series converging absolutely. A function $f\in X_c\cap
  C(0,\infty)$ is **Mellin bandlimited** to $[-\pi T,\pi T]$ if
  $\mathcal Mf(c+i\tau)=0$ for $|\tau|>\pi T$. Let
  $\mathrm{lin}_c(x)=x^{-c}\,\mathrm{sinc}(\log x)$, with
  $\mathrm{sinc}\,u=\sin(\pi u)/(\pi u)$ and $\mathrm{sinc}\,0=1$; then
  $\mathcal M[\mathrm{lin}_c](c+i\tau)=\mathbf 1_{[-\pi,\pi]}(\tau)$ in the
  $L^2$ sense of item 6.10, and $\mathrm{lin}_c(e^k)=\delta_{k0}$ for
  $k\in\mathbb Z$. For $f$ Mellin bandlimited to $[-\pi T,\pi T]$
  (exponential sampling formula)
  $$f(x)=\sum_{k\in\mathbb Z}f(e^{k/T})\,\mathrm{lin}_{c/T}\bigl(e^{-k}x^T
  \bigr),\qquad x>0,$$
  the series converging absolutely for every $x>0$, and $x^c$ times the series converging
  uniformly on $(0,\infty)$.

## 7. Mellin–Barnes integrals and asymptotics

A **Mellin–Barnes integral** is a contour integral
$\frac1{2\pi i}\int_Lg(s)z^{\mp s}\,ds$ whose integrand $g$ is a ratio of
products of gamma functions, the contour $L$ separating the poles of the
gamma functions of the form $\Gamma(b+\beta s)$ from those of the form
$\Gamma(a-\alpha s)$. Closing the contour on one side or the other turns
such an integral into a convergent series or an asymptotic expansion. The
statements cover the gamma-function estimates that control convergence,
the basic Mellin–Barnes integrals and Barnes' lemmas, the Barnes
representations of hypergeometric functions, the Meijer $G$- and Fox
$H$-functions with their Mellin transforms, and the Mellin transform method
for asymptotic expansions of functions, harmonic sums and integrals. A
contour is **separating** if every pole of each gamma function
$\Gamma(b+\beta s)$, $\beta>0$, lies to its left and every pole of each
$\Gamma(a-\alpha s)$, $\alpha>0$, lies to its right; a separating vertical
line, indented if necessary, exists exactly when the two families of poles
are disjoint.

* **7.1. Gamma-function estimates.** Stirling's formula
  $\Gamma(z)=\sqrt{2\pi}\,z^{z-1/2}e^{-z}\bigl(1+O(z^{-1})\bigr)$ holds as
  $|z|\to\infty$ uniformly in $|\arg z|\le\pi-\delta$, $\delta>0$. On
  vertical lines, uniformly for $\sigma$ in compact sets,
  $$|\Gamma(\sigma+i\tau)|=\sqrt{2\pi}\,|\tau|^{\sigma-1/2}
  e^{-\pi|\tau|/2}\bigl(1+O(|\tau|^{-1})\bigr),\qquad|\tau|\to\infty.$$
  For complex $a,b$, $\Gamma(z+a)/\Gamma(z+b)=z^{a-b}\bigl(1+O(z^{-1})
  \bigr)$ in the same sector. More generally, for
  $P(s)=\prod_{r=1}^p\Gamma(\alpha_rs+a_r)/\prod_{r=1}^q\Gamma(\beta_rs+b_r)$
  with $\alpha_r,\beta_r>0$, put
  $$\kappa=\sum_r\beta_r-\sum_r\alpha_r,\quad h=\prod_r\alpha_r^{\alpha_r}
  \prod_r\beta_r^{-\beta_r},\quad\vartheta=\sum_ra_r-\sum_rb_r+
  \tfrac12(q-p+1);$$
  then $\log P(s)=-\kappa s\log s+s(\kappa+\log h)+(\vartheta-\frac12)
  \log s+\log A_0+O(s^{-1})$ uniformly in $|\arg s|\le\pi-\delta$, with a
  constant $A_0\ne0$, and the $O(s^{-1})$ term has a full asymptotic
  expansion in powers of $s^{-1}$.

* **7.2. Convergence of Mellin–Barnes integrals.** Let
  $$g(s)=\frac{\prod_{r=1}^m\Gamma(b_r-\beta_rs)\prod_{r=1}^n
  \Gamma(1-a_r+\alpha_rs)}{\prod_{r=m+1}^q\Gamma(1-b_r+\beta_rs)
  \prod_{r=n+1}^p\Gamma(a_r-\alpha_rs)},\qquad\alpha_r,\beta_r>0,$$
  and consider $\frac1{2\pi i}\int_Lg(s)z^s\,ds$. Along a separating
  vertical line the integral converges absolutely for
  $$|\arg z|<\tfrac\pi2\Bigl(\sum_{r\le n}\alpha_r+\sum_{r\le m}\beta_r-
  \sum_{r>n}\alpha_r-\sum_{r>m}\beta_r\Bigr),$$
  that is, in a sector of half-angle $\frac\pi2$ times the number of
  gamma functions in the numerator minus the number in the denominator,
  each counted with its multiplicity. Along a loop from $+\infty$ that
  encircles the poles of $\Gamma(b_r-\beta_rs)$, $r\le m$, in the negative
  sense, the integral converges for every $z\ne0$ when $\kappa>0$, and for
  $0<|z|<h^{-1}$ when $\kappa=0$, with
  $\kappa=\sum_{r=1}^q\beta_r-\sum_{r=1}^p\alpha_r$ and
  $h=\prod_{r=1}^p\alpha_r^{\alpha_r}\prod_{r=1}^q\beta_r^{-\beta_r}$ (the
  constants of item 7.1 for all $p$ upper and $q$ lower gamma factors).

* **7.3. Basic Mellin–Barnes integrals.** With vertical paths
  $\mathrm{Re}\,s=c$:
  - (Cahen–Mellin) $e^{-z}=\frac1{2\pi i}\int_{(c)}\Gamma(s)z^{-s}\,ds$ for
    $c>0$ and $|\arg z|<\frac\pi2$; with the line replaced by a loop that
    starts and ends at $\infty$ in $\mathrm{Re}\,s<0$ and encircles all
    poles of $\Gamma$, the formula holds for every $z\ne0$;
  - $\Gamma(a)(1+z)^{-a}=\frac1{2\pi i}\int_{(c)}\Gamma(s)\Gamma(a-s)
    z^{-s}\,ds$ for $0<c<\mathrm{Re}\,a$ and $|\arg z|<\pi$; in particular
    $(1+z)^{-1}=\frac1{2\pi i}\int_{(c)}\frac{\pi}{\sin\pi s}z^{-s}\,ds$
    for $0<c<1$;
  - $\frac1{2\pi i}\int_{(c)}\Gamma(s+a)\Gamma(b-s)z^{-s}\,ds=\Gamma(a+b)
    z^a(1+z)^{-a-b}$ for $-\mathrm{Re}\,a<c<\mathrm{Re}\,b$ and
    $|\arg z|<\pi$;
  - $\frac1{2\pi i}\int_{(c)}\Gamma(s+a)\Gamma(s+b)z^{-s}\,ds=
    2z^{(a+b)/2}K_{a-b}(2\sqrt z)$ for $c>\max(-\mathrm{Re}\,a,
    -\mathrm{Re}\,b)$ and $|\arg z|<\pi$.

* **7.4. Discontinuous integrals and Perron's formula.** For $c>0$ and
  $x>0$,
  $$\lim_{T\to\infty}\frac1{2\pi i}\int_{c-iT}^{c+iT}x^s\,\frac{ds}s=
  \begin{cases}0,&0<x<1,\\ \frac12,&x=1,\\ 1,&x>1.\end{cases}$$
  If the Dirichlet series $D(s)=\sum_{n\ge1}a_nn^{-s}$ has abscissa of
  absolute convergence $\sigma_0$, then for $c>\max(0,\sigma_0)$ and $x>0$
  $${\sum_{n\le x}}'a_n=\lim_{T\to\infty}\frac1{2\pi i}\int_{c-iT}^{c+iT}
  D(s)\,x^s\,\frac{ds}s,$$
  where the prime means that, when $x$ is an integer, the last term is
  replaced by $\frac12a_x$.

* **7.5. Barnes' first lemma.** If no pole of $\Gamma(a+s)\Gamma(b+s)$
  coincides with a pole of $\Gamma(c-s)\Gamma(d-s)$, that is, if none of
  $a+c,a+d,b+c,b+d$ is a non-positive integer, then along a separating
  contour from $-i\infty$ to $i\infty$
  $$\frac1{2\pi i}\int_{-i\infty}^{i\infty}\Gamma(a+s)\Gamma(b+s)
  \Gamma(c-s)\Gamma(d-s)\,ds=\frac{\Gamma(a+c)\Gamma(a+d)\Gamma(b+c)
  \Gamma(b+d)}{\Gamma(a+b+c+d)}.$$

* **7.6. Barnes' second lemma.** Let $e=a+b+c+d$ and suppose that none of
  $a,b,c,a+d,b+d,c+d$ is a non-positive integer. Along a contour separating
  the poles of $\Gamma(a+s)\Gamma(b+s)\Gamma(c+s)$ from those of
  $\Gamma(d-s)\Gamma(-s)$,
  $$\frac1{2\pi i}\int_{-i\infty}^{i\infty}\frac{\Gamma(a+s)\Gamma(b+s)
  \Gamma(c+s)\Gamma(d-s)\Gamma(-s)}{\Gamma(e+s)}\,ds=\frac{\Gamma(a)
  \Gamma(b)\Gamma(c)\Gamma(a+d)\Gamma(b+d)\Gamma(c+d)}{\Gamma(e-a)
  \Gamma(e-b)\Gamma(e-c)}.$$

* **7.7. Barnes integral for the Gauss function.** If neither $a$ nor $b$
  is a non-positive integer, then
  $$\frac{\Gamma(a)\Gamma(b)}{\Gamma(c)}\,{}_2F_1(a,b;c;z)=\frac1{2\pi i}
  \int_{-i\infty}^{i\infty}\frac{\Gamma(a+s)\Gamma(b+s)\Gamma(-s)}
  {\Gamma(c+s)}\,(-z)^s\,ds,$$
  the contour separating the poles of $\Gamma(-s)$ from those of
  $\Gamma(a+s)\Gamma(b+s)$. The integral converges for $|\arg(-z)|<\pi$
  and gives the analytic continuation of ${}_2F_1$ to
  $\mathbb C\setminus[0,\infty)$, where ${}_2F_1(a,b;c;z)/\Gamma(c)$ is
  understood for $c$ a non-positive integer. Closing the contour to the
  left gives, for $a-b\notin\mathbb Z$ and $|\arg(-z)|<\pi$,
  $$\begin{aligned}{}_2F_1(a,b;c;z)&=\frac{\Gamma(c)\Gamma(b-a)}
  {\Gamma(b)\Gamma(c-a)}(-z)^{-a}{}_2F_1(a,1+a-c;1+a-b;z^{-1})\\
  &\quad+\frac{\Gamma(c)\Gamma(a-b)}{\Gamma(a)\Gamma(c-b)}(-z)^{-b}
  {}_2F_1(b,1+b-c;1+b-a;z^{-1}).\end{aligned}$$
  When $a-b$ is an integer the poles coalesce and logarithmic terms appear.

* **7.8. Barnes integrals for confluent functions.** If $a$ is not a
  non-positive integer, then
  $$\frac{\Gamma(a)}{\Gamma(b)}\,{}_1F_1(a;b;z)=\frac1{2\pi i}
  \int_{-i\infty}^{i\infty}\frac{\Gamma(-s)\Gamma(a+s)}{\Gamma(b+s)}
  (-z)^s\,ds,\qquad|\arg(-z)|<\tfrac\pi2,$$
  on a separating contour, and moving the contour to the left gives the
  algebraic expansion
  $${}_1F_1(a;b;z)\sim\frac{\Gamma(b)}{\Gamma(b-a)}(-z)^{-a}\sum_{k\ge0}
  \frac{(a)_k(1+a-b)_k}{k!}(-z)^{-k},\qquad|z|\to\infty,\
  |\arg(-z)|<\tfrac\pi2.$$
  If neither $a$ nor $1+a-b$ is a non-positive integer, then
  $$\Gamma(a)\Gamma(1+a-b)\,z^aU(a;b;z)=\frac1{2\pi i}\int_{-i\infty}
  ^{i\infty}\Gamma(-s)\Gamma(a+s)\Gamma(1+a-b+s)\,z^{-s}\,ds,
  \qquad|\arg z|<\tfrac{3\pi}2,$$
  and moving the contour to the right gives
  $U(a;b;z)\sim z^{-a}\sum_{k\ge0}(a)_k(1+a-b)_k(-z)^{-k}/k!$ as
  $|z|\to\infty$ in $|\arg z|<\frac{3\pi}2$. Replacing the vertical path
  by a loop around the poles of $\Gamma(-s)$ removes the restriction on
  $\arg z$ in the representation of ${}_1F_1$.

* **7.9. Meijer's $G$-function.** Let $0\le m\le q$, $0\le n\le p$, and let
  $a_1,\dots,a_p,b_1,\dots,b_q\in\mathbb C$ with $a_k-b_j\notin\{1,2,
  \dots\}$ for $k\le n$, $j\le m$. Then
  $$G^{m,n}_{p,q}\Bigl(z\,\Bigm|\,{a_1,\dots,a_p\atop b_1,\dots,b_q}\Bigr)
  =\frac1{2\pi i}\int_L\frac{\prod_{j=1}^m\Gamma(b_j+s)\prod_{j=1}^n
  \Gamma(1-a_j-s)}{\prod_{j=m+1}^q\Gamma(1-b_j-s)\prod_{j=n+1}^p
  \Gamma(a_j+s)}\,z^{-s}\,ds,$$
  where $L$ separates the poles of the $\Gamma(b_j+s)$ (to its left) from
  those of the $\Gamma(1-a_j-s)$ (to its right) and is one of:
  - a vertical line, indented if necessary; the integral converges when
    $p+q<2(m+n)$ and $|\arg z|<(m+n-\frac{p+q}2)\pi$;
  - a loop beginning and ending at $-\infty$ and encircling the poles of
    the $\Gamma(b_j+s)$ once in the positive sense; it converges for all
    $z\ne0$ if $p<q$, and for $0<|z|<1$ if $p=q\ge1$;
  - a loop beginning and ending at $+\infty$ and encircling the poles of
    the $\Gamma(1-a_j-s)$ once in the negative sense; it converges for all
    $z\ne0$ if $p>q$, and for $|z|>1$ if $p=q\ge1$.
  When two of these definitions apply they agree. If $b_j-b_k\notin
  \mathbb Z$ for $j\ne k\le m$, and $p<q$, or $p=q$ and $|z|<1$, the sum
  of residues is
  $$G^{m,n}_{p,q}(z)=\sum_{k=1}^m\frac{\prod_{j\le m,j\ne k}\Gamma(b_j-b_k)
  \prod_{j\le n}\Gamma(1+b_k-a_j)}{\prod_{j>m}\Gamma(1+b_k-b_j)
  \prod_{j>n}\Gamma(a_j-b_k)}\,z^{b_k}\,
  {}_pF_{q-1}\Bigl({1+b_k-a_1,\dots,1+b_k-a_p\atop1+b_k-b_1,\dots,*,\dots,
  1+b_k-b_q};(-1)^{p-m-n}z\Bigr),$$
  where $*$ marks the omitted parameter $1+b_k-b_k$; coincident poles give
  logarithmic terms. Examples are
  $G^{1,0}_{0,1}(z\,|\,0)=e^{-z}$, $G^{1,1}_{1,1}(z\,|\,{1-a\atop0})=
  \Gamma(a)(1+z)^{-a}$ and
  $G^{1,0}_{0,2}(\frac{z^2}4\,|\,{\nu/2,\,-\nu/2})=J_\nu(z)$ for $z>0$.

* **7.10. Mellin transform of the $G$-function.** If
  $-\min_{j\le m}\mathrm{Re}\,b_j<\mathrm{Re}\,s<1-\max_{k\le n}
  \mathrm{Re}\,a_k$, $2(m+n)>p+q$, and $\omega\ne0$ with
  $|\arg\omega|<(m+n-\frac{p+q}2)\pi$, then
  $$\int_0^\infty x^{s-1}G^{m,n}_{p,q}\Bigl(\omega x\,\Bigm|\,{a_1,\dots,
  a_p\atop b_1,\dots,b_q}\Bigr)dx=\omega^{-s}\,
  \frac{\prod_{j=1}^m\Gamma(b_j+s)\prod_{j=1}^n\Gamma(1-a_j-s)}
  {\prod_{j=m+1}^q\Gamma(1-b_j-s)\prod_{j=n+1}^p\Gamma(a_j+s)}.$$
  The formula also holds in certain balanced cases $2(m+n)=p+q$ under an
  additional restriction on $\mathrm{Re}\,s$ and on the parameters.
  Consequently the Mellin convolution and the product-kernel integral
  (item 6.8) of two $G$-functions are again $G$-functions, which is the
  basis of the evaluation of definite integrals of special functions by
  Mellin transforms.

* **7.11. Fox's $H$-function.** Let $\alpha_1,\dots,\alpha_p,\beta_1,\dots,
  \beta_q>0$ and suppose that no pole of a $\Gamma(b_j+\beta_js)$,
  $j\le m$, coincides with a pole of a $\Gamma(1-a_k-\alpha_ks)$, $k\le n$.
  Then
  $$H^{m,n}_{p,q}\Bigl(z\,\Bigm|\,{(a_j,\alpha_j)\atop(b_j,\beta_j)}\Bigr)
  =\frac1{2\pi i}\int_L\frac{\prod_{j=1}^m\Gamma(b_j+\beta_js)
  \prod_{j=1}^n\Gamma(1-a_j-\alpha_js)}{\prod_{j=m+1}^q\Gamma(1-b_j-\beta_js)
  \prod_{j=n+1}^p\Gamma(a_j+\alpha_js)}\,z^{-s}\,ds$$
  on a separating contour. On a vertical line the integral converges
  absolutely for $|\arg z|<\frac\pi2\Delta$, where
  $\Delta=\sum_{j\le n}\alpha_j-\sum_{j>n}\alpha_j+\sum_{j\le m}\beta_j-
  \sum_{j>m}\beta_j>0$. With all $\alpha_j=\beta_j=1$ it is
  $G^{m,n}_{p,q}$. In that case, for real $x>0$, item 6.7 shows that the
  Mellin transform of $x\mapsto H^{m,n}_{p,q}(x)$ on the strip between the
  two families of poles is the gamma ratio in the integrand.

* **7.12. Singular expansion and analytic continuation.** Let $f$ be
  locally integrable on $(0,\infty)$ with fundamental strip
  $a<\mathrm{Re}\,s<b$, and suppose that
  $f(x)\sim\sum_{k\ge0}A_kx^{a_k}$ as $x\to0^+$, with
  $\mathrm{Re}\,a_k$ increasing to $\infty$ and $-\mathrm{Re}\,a_0=a$.
  Then $\mathcal Mf$ continues meromorphically to $\mathrm{Re}\,s<b$, with
  simple poles at $s=-a_k$ and residues $A_k$. Symmetrically, if
  $f(x)\sim\sum_kB_kx^{-b_k}$ as $x\to\infty$ with $\mathrm{Re}\,b_k$
  increasing to $\infty$ and $\mathrm{Re}\,b_0=b$, then $\mathcal Mf$
  continues to $\mathrm{Re}\,s>a$ with simple poles at $s=b_k$ and residues
  $-B_k$. A term $x^{a_k}(\log x)^n$ gives a pole of order $n+1$ instead.
  If $f(x)\sim e^{-dx^{-\mu}}\sum_kA_kx^{a_k}$ as $x\to0^+$ with
  $\mathrm{Re}\,d>0$, $\mu>0$, then $a=-\infty$; if $\mathrm{Re}\,d=0\ne
  \mathrm{Im}\,d$ the continuation to the left is holomorphic, with
  $\mathcal Mf(\sigma+i\tau)=O(|\tau|^{(a-\sigma)/\mu-1/2})$.

* **7.13. Asymptotic expansion from the poles of the transform.** Let
  $f(x)=\frac1{2\pi i}\int_{(c)}F(s)x^{-s}\,ds$, where $F$ is meromorphic
  in a right half-plane $\mathrm{Re}\,s\ge c$ with poles
  $\lambda_0,\lambda_1,\dots$, $c<\mathrm{Re}\,\lambda_0<
  \mathrm{Re}\,\lambda_1<\cdots$; suppose that $F(\sigma+i\tau)\to0$ as
  $|\tau|\to\infty$ uniformly in every strip of finite width, and that
  between consecutive poles there are lines $\mathrm{Re}\,s=\beta_n$,
  $\mathrm{Re}\,\lambda_n<\beta_n<\mathrm{Re}\,\lambda_{n+1}$, on which the
  inversion integral converges uniformly for $x\ge X$. Then
  $$f(x)=-\sum_{\nu=0}^n\mathop{\mathrm{Res}}_{s=\lambda_\nu}\bigl(F(s)
  x^{-s}\bigr)+O(x^{-\beta_n}),\qquad x\to\infty,$$
  each residue being $x^{-\lambda_\nu}$ times a polynomial in $\log x$ of
  degree one less than the order of the pole. The same statement with
  poles in a left half-plane, the residues taken with the plus sign and
  $x\to0^+$, gives the expansion at $0$. If the transform continues
  without poles to the right and the hypotheses hold on lines arbitrarily
  far to the right, then $f(x)=O(x^{-\beta})$ for every $\beta$; this is
  the case of $e^{-x}$ as $x\to\infty$.

* **7.14. Harmonic sums.** Let $g(x)=\sum_k\lambda_kf(\mu_kx)$ with
  $\mu_k>0$, and let $\Lambda(s)=\sum_k\lambda_k\mu_k^{-s}$ converge
  absolutely on a strip in which $f\in X_{(a,b)}$. Then
  $\mathcal Mg(s)=\Lambda(s)\,\mathcal Mf(s)$ there, and item 7.13 turns
  the poles of $\Lambda\,\mathcal Mf$ into the asymptotic expansion of $g$
  at $0$ or at $\infty$. For $\mu_k=k$, $\lambda_k=1$ and $f$ with
  $f(x)\sim f(0^+)+\sum_{k\ge1}A_kx^{\alpha_k}$ as $x\to0^+$, $f(x)=O(x^{-b})$
  as $x\to\infty$, $b>1$, and $0<\mathrm{Re}\,\alpha_1<\mathrm{Re}\,\alpha_2<
  \cdots\to\infty$, this gives the Euler–Maclaurin
  form
  $$\sum_{n=1}^\infty f(nx)\sim\frac1x\int_0^\infty f(t)\,dt-\frac12f(0^+)
  +\sum_{k\ge1}A_k\,\zeta(-\alpha_k)\,x^{\alpha_k},\qquad x\to0^+,$$
  valid when $\zeta(s)\mathcal Mf(s)$ (continued as in item 7.12) satisfies
  the hypotheses of item 7.13 on the lines used, for instance when $\mathcal
  Mf(\sigma+i\tau)$ decays faster than every power of $|\tau|$ uniformly in
  vertical strips.
  For $f(x)=e^{-x^2}$ the poles of $\Gamma(s/2)$ at $s=-2,-4,\dots$ are
  cancelled by the trivial zeros of $\zeta$, and
  $\sum_{n\ge1}e^{-an^2}=\frac12\sqrt{\pi/a}-\frac12+\sqrt{\pi/a}
  \sum_{n\ge1}e^{-\pi^2n^2/a}$ for $\mathrm{Re}\,a>0$.

* **7.15. Asymptotics of Mellin-convolution integrals.** For
  $I(\lambda)=\int_0^\infty f(t)\,h(\lambda t)\,dt$ the product-kernel rule
  (item 6.8) gives $\mathcal MI(s)=\mathcal Mf(1-s)\,\mathcal Mh(s)$ on a
  common strip, and item 7.13 yields the expansion of $I(\lambda)$ as
  $\lambda\to\infty$ or $\lambda\to0^+$ from the poles of
  $\mathcal Mf(1-s)$, determined by the behaviour of $f$ at $0$ (item 7.12),
  and of $\mathcal Mh$; when poles of the two factors coincide, the
  expansion contains $\log\lambda$. Two instances:
  - (Watson's lemma) if $f$ is locally integrable on $(0,\infty)$,
    $f(t)=O(e^{Ct})$ as $t\to\infty$ and $f(t)\sim\sum_{n\ge0}a_nt^{\lambda_n}$
    as $t\to0^+$, with $-1<\mathrm{Re}\,\lambda_0<\mathrm{Re}\,\lambda_1<
    \cdots\to\infty$, then
    $\int_0^\infty f(t)e^{-\lambda t}\,dt\sim\sum_{n\ge0}a_n
    \Gamma(\lambda_n+1)\lambda^{-\lambda_n-1}$ as $\lambda\to\infty$;
  - for $|\arg z|<\frac{3\pi}2$,
    $e^zE_1(z)=\frac1{2\pi i}\int_{(c)}\Gamma(s)\frac{\pi}{\sin\pi s}
    z^{-s}\,ds$ with $0<c<1$; the double poles at $s=-k$ give the
    convergent expansion $e^zE_1(z)=\sum_{k\ge0}\frac{z^k}{k!}
    (\psi(k+1)-\log z)$, and the simple poles at $s=k+1$ give
    $e^zE_1(z)\sim\sum_{k\ge0}(-1)^kk!\,z^{-k-1}$ as $|z|\to\infty$ in that
    sector.

## 8. The Hilbert transform

The Hilbert transform on the line is the principal-value convolution with
$1/(\pi x)$. With the Fourier normalization of the preamble it is the
Fourier multiplier $-i\,\mathrm{sgn}\,\xi$, an isometry of $L^2$ with square
$-I$, and it is bounded on $L^p$ exactly for $1<p<\infty$. Its range on
$L^2$ is described by Titchmarsh's theorem on boundary values of analytic
functions in the upper half-plane. The section also covers the conjugate
function on the circle, the product and composition identities, and exact
transform pairs, among them pairs involving the Dawson, Bessel, Struve and
exponential integrals. Throughout, $f\in L^p$ means $f\in L^p(\mathbb R)$
unless the circle is named.

* **8.1. Definition.** For $f\in L^p(\mathbb R)$, $1\le p<\infty$, and
  $\varepsilon>0$ the truncated Hilbert transform
  $$H^{(\varepsilon)}f(x)=\frac1\pi\int_{|x-y|\ge\varepsilon}
  \frac{f(y)}{x-y}\,dy$$
  converges absolutely by Hölder's inequality. The Hilbert transform is
  $$Hf(x)=\frac1\pi\,\mathrm{p.v.}\!\int_{-\infty}^{\infty}\frac{f(y)}{x-y}\,dy
  =\lim_{\varepsilon\to0+}H^{(\varepsilon)}f(x)$$
  at every $x$ where the limit exists. For a Schwartz function the limit
  exists at every $x$, and $H\varphi=W_0*\varphi$, where $W_0\in\mathcal
  S'(\mathbb R)$ is the distribution $\frac1\pi\,\mathrm{p.v.}\,\frac1x$.
  The limit also exists at every point near which an integrable $f$ is
  Hölder continuous. The kernel sign is that of the preamble; the opposite
  sign, kernel $1/(\pi(y-x))$, also occurs in the literature and changes the
  sign of every transform pair below.

* **8.2. Existence almost everywhere.** For $f\in L^p(\mathbb R)$,
  $1\le p<\infty$, the limit $\lim_{\varepsilon\to0+}H^{(\varepsilon)}f(x)$
  exists for almost every $x$. For $1<p<\infty$ it also converges in $L^p$,
  and the maximal Hilbert transform
  $H^{(*)}f=\sup_{\varepsilon>0}|H^{(\varepsilon)}f|$ satisfies
  $\|H^{(*)}f\|_{L^p}\le C\max\bigl(p,(p-1)^{-2}\bigr)\|f\|_{L^p}$ with an
  absolute constant $C$. In general $H^{(*)}f\ne|Hf|$.

* **8.3. Fourier multiplier and $L^2$ theory.** For $f\in L^2(\mathbb R)$,
  $$\widehat{Hf}(\xi)=-i\,\mathrm{sgn}(\xi)\,\hat f(\xi)\qquad
  \text{for a.e. }\xi.$$
  Consequently $\|Hf\|_{L^2}=\|f\|_{L^2}$, $H^2=-I$, and the adjoint and
  the transpose of $H$ are both $-H$. If $f_1\in L^{p}$ and $f_2\in L^{q}$
  with $1<p<\infty$ and $1/p+1/q=1$, then
  $$\int_{\mathbb R}Hf_1\,f_2\,dx=-\int_{\mathbb R}f_1\,Hf_2\,dx,\qquad
  \int_{\mathbb R}Hf_1\,Hf_2\,dx=\int_{\mathbb R}f_1f_2\,dx,$$
  and $H(Hf_1)=-f_1$ almost everywhere.

* **8.4. M. Riesz theorem with the sharp constant.** For $1<p<\infty$, $H$
  extends from $\mathcal S(\mathbb R)$ to a bounded operator on
  $L^p(\mathbb R)$, agreeing with the almost-everywhere limit of item 8.2,
  and its norm is
  $$\|H\|_{L^p\to L^p}=\begin{cases}\tan\dfrac{\pi}{2p},&1<p\le2,\\[2mm]
  \cot\dfrac{\pi}{2p},&2\le p<\infty.\end{cases}$$
  In particular $\|H\|_{L^2\to L^2}=1$, and the elementary bounds
  $\|H\|_{L^p\to L^p}\le2p$ for $p\ge2$ and $\le2p/(p-1)$ for $1<p\le2$
  hold. For real-valued Schwartz $f$ one has Cotlar's identity
  $(Hf)^2=f^2+2H(f\,Hf)$.

* **8.5. Weak type $(1,1)$.** There is a constant $C$ such that for all
  $f\in L^1(\mathbb R)$ and $\lambda>0$,
  $$\bigl|\{x:|Hf(x)|>\lambda\}\bigr|\le\frac C\lambda\,\|f\|_{L^1};$$
  the same holds for $H^{(*)}$. The best constant for $H$ is
  $$C=\Bigl(1+\frac1{3^2}+\frac1{5^2}+\cdots\Bigr)\Big/
  \Bigl(1-\frac1{3^2}+\frac1{5^2}-\cdots\Bigr).$$
  For a measurable $E\subset\mathbb R$ of finite measure the distribution
  of $H\mathbf 1_E$ is explicit:
  $$\bigl|\{x:|H\mathbf 1_E(x)|>\alpha\}\bigr|
  =\frac{4|E|}{e^{\pi\alpha}-e^{-\pi\alpha}},\qquad\alpha>0.$$

* **8.6. The endpoints $p=1$ and $p=\infty$.** $H$ is not bounded on
  $L^1(\mathbb R)$ or on $L^\infty(\mathbb R)$: for $a<b$ the function
  $H\mathbf 1_{[a,b]}$ of item 8.15 is unbounded near $a$ and $b$ and is
  not integrable, since it behaves like $(b-a)/(\pi x)$ as $|x|\to\infty$.
  If $f\in L^1$ and $Hf\in L^1$, then $\int_{\mathbb R}f\,dx=0$ (Kober), and
  this condition is not sufficient for $Hf\in L^1$. If both $f$ and $Hf$
  lie in $L^1$, then $H(Hf)=-f$ almost everywhere (Hille–Tamarkin).

* **8.7. Poisson and conjugate Poisson kernels.** For $y>0$ let
  $$P_y(x)=\frac1\pi\frac{y}{x^2+y^2},\qquad Q_y(x)=\frac1\pi\frac{x}{x^2+y^2}.$$
  For real $f\in L^p$, $1\le p<\infty$, the function
  $$F_f(z)=\frac i\pi\int_{\mathbb R}\frac{f(t)}{z-t}\,dt
  =(P_y*f)(x)+i(Q_y*f)(x),\qquad z=x+iy,\ y>0,$$
  is holomorphic in the upper half-plane. As $y\to0+$, $f*Q_y-H^{(y)}f\to0$
  in $L^p$ and almost everywhere, so $P_y*f+iQ_y*f\to f+iHf$ almost
  everywhere. Moreover $\widehat{Q_y}(\xi)=-i\,\mathrm{sgn}(\xi)\,e^{-2\pi
  y|\xi|}$, $H(P_y)=Q_y$, and $f*Q_y=(Hf)*P_y$ for $f\in L^p$,
  $1<p<\infty$.

* **8.8. Titchmarsh's theorem.** For $F\in L^2(\mathbb R)$ the following
  are equivalent.
  - $\mathrm{Im}\,F=H(\mathrm{Re}\,F)$ almost everywhere.
  - $\mathrm{Re}\,F=-H(\mathrm{Im}\,F)$ almost everywhere.
  - $\hat F(\xi)=0$ for almost every $\xi<0$.
  - $F$ is the almost-everywhere limit $F(x)=\lim_{y\to0+}G(x+iy)$ of a
    function $G$ holomorphic in the upper half-plane with
    $\sup_{y>0}\int_{\mathbb R}|G(x+iy)|^2\,dx<\infty$.

  Then $G(z)=\int_0^\infty\hat F(\xi)e^{2\pi iz\xi}\,d\xi$. For example,
  $F(x)=1/(x+a+ib)$ with $a\in\mathbb R$ and $b>0$ satisfies these
  conditions.

* **8.9. Translations, dilations and reflection.** With
  $\tau_af(x)=f(x-a)$ for $a\in\mathbb R$, $S_af(x)=f(ax)$ for $a>0$ and
  $Rf(x)=f(-x)$, one has $H\tau_a=\tau_aH$, $HS_a=S_aH$ and $HR=-RH$. Hence
  $H$ maps even functions to odd functions and odd functions to even
  functions; for $x\neq0$,
  $$Hf(x)=\frac{2x}\pi\,\mathrm{p.v.}\!\int_0^\infty\frac{f(y)}{x^2-y^2}\,dy
  \ \ (f\text{ even}),\qquad
  Hf(x)=\frac2\pi\,\mathrm{p.v.}\!\int_0^\infty\frac{y\,f(y)}{x^2-y^2}\,dy
  \ \ (f\text{ odd}).$$
  Conversely, a bounded linear operator on $L^2(\mathbb R)$ that commutes
  with translations and positive dilations and anticommutes with $R$ is a
  constant multiple of $H$. A bounded operator on $L^p$, $1<p<\infty$, that
  commutes with translations and positive dilations has the form $aI+bH$.

* **8.10. Moments and convolution.** If $f$ and $xf$ lie in $L^p$ for some
  $1<p<\infty$ and $f\in L^1$, then
  $$H(xf)(x)=x\,Hf(x)-\frac1\pi\int_{\mathbb R}f(t)\,dt.$$
  More generally, if $x^nf\in L^p$ and the moments
  $\int t^mf(t)\,dt$, $0\le m\le n-1$, converge, then
  $H(x^nf)(x)=x^nHf(x)-\frac1\pi\sum_{k=0}^{n-1}x^k\int t^{n-1-k}f(t)\,dt$.
  For convolutions, $H(f*h)=(Hf)*h=f*(Hh)$ whenever the convolutions are
  defined, for instance for $f\in L^p$, $1<p<\infty$, and $h\in L^1$.

* **8.11. Products: Bedrosian and Tricomi.** (Bedrosian) Let
  $f,g\in L^2(\mathbb R)$ and $a>0$, with $\hat f(\xi)=0$ for $|\xi|>a$ and
  $\hat g(\xi)=0$ for $|\xi|<a$. Then $H(fg)=f\,Hg$. (Tricomi) If $f\in
  L^{p_1}$ and $g\in L^{p_2}$ with $p_1,p_2>1$ and $1/p_1+1/p_2<1$, then
  almost everywhere
  $$H\bigl(f\,Hg+g\,Hf\bigr)=Hf\,Hg-fg.$$
  If $f$ and $g$ are eigenfunctions of $H$ with eigenvalues $\alpha$ and
  $\beta$ (item 8.13) and $\alpha+\beta\ne0$, then
  $H(fg)=\frac{\alpha\beta-1}{\alpha+\beta}\,fg$.

* **8.12. Hardy–Poincaré–Bertrand formula.** Let $\varphi_1\in L^p$ and
  $\varphi_2\in L^q$ with $1<p,q<\infty$ and $1/p+1/q=1$. Then for almost
  every $t$,
  $$\frac1\pi\,\mathrm{p.v.}\!\int\frac{\varphi_1(x)}{x-t}
  \Bigl(\frac1\pi\,\mathrm{p.v.}\!\int\frac{\varphi_2(y)}{y-x}\,dy\Bigr)dx
  =\frac1\pi\,\mathrm{p.v.}\!\int\varphi_2(y)\Bigl(\frac1\pi\,\mathrm{p.v.}
  \!\int\frac{\varphi_1(x)\,dx}{(x-t)(y-x)}\Bigr)dy-\varphi_1(t)\varphi_2(t),$$
  all integrals over $\mathbb R$. Thus the order of two principal-value
  integrations may be interchanged at the cost of the term
  $-\varphi_1(t)\varphi_2(t)$.

* **8.13. Eigenfunctions and Riesz projections.** The spectrum of $H$ on
  $L^2(\mathbb R)$ consists of the eigenvalues $\pm i$. The operators
  $P_\pm=\frac12(I\pm iH)$ are the complementary orthogonal projections
  with $\widehat{P_\pm f}=\mathbf 1_{\{\pm\xi>0\}}\hat f$, and
  $H=-i(P_+-P_-)$; the range of $P_+$ is the space of item 8.8. The
  functions
  $$\phi_n(x)=\frac{(1+ix)^n}{(1-ix)^{n+1}},\qquad n\in\mathbb Z,$$
  form a complete orthogonal system in $L^2(\mathbb R)$, each of norm
  $\sqrt\pi$, and $H\phi_n=-i\phi_n$ for $n\ge0$, $H\phi_n=i\phi_n$ for
  $n<0$.

* **8.14. Hilbert transform on the circle.** For $f\in L^1(\mathbb T)$,
  $\mathbb T=\mathbb R/2\pi\mathbb Z$, with Fourier coefficients
  $c_m(f)=\frac1{2\pi}\int_{-\pi}^{\pi}f(\theta)e^{-im\theta}\,d\theta$,
  the conjugate function is
  $$\tilde f(x)=\frac1{2\pi}\,\mathrm{p.v.}\!\int_{-\pi}^{\pi}
  f(x-s)\cot\frac s2\,ds .$$
  On trigonometric polynomials and on $L^2(\mathbb T)$,
  $c_m(\tilde f)=-i\,\mathrm{sgn}(m)\,c_m(f)$; thus $\widetilde{\cos
  n\theta}=\sin n\theta$ and $\widetilde{\sin n\theta}=-\cos n\theta$ for
  $n\ge1$, and $\tilde 1=0$. For $f\in L^p(\mathbb T)$, $1<p<\infty$,
  $$\tilde{\tilde f}=-f+c_0(f),$$
  and $f\mapsto\tilde f$ is bounded on $L^p(\mathbb T)$ with the same norm
  as $H$ on $L^p(\mathbb R)$ (item 8.4). The boundedness is equivalent to
  the convergence in $L^p(\mathbb T)$ of the partial sums of the Fourier
  series of every $f\in L^p(\mathbb T)$. The kernel $\cot(s/2)$ is the
  boundary value, as $r\to1-$, of the conjugate Poisson kernel
  $2r\sin s/(1-2r\cos s+r^2)$ of the unit disc.

* **8.15. Elementary pairs.** For $a>0$ and $\alpha\in\mathbb R$, $b>0$:
  $$H(\cos ax)=\sin ax,\qquad H(\sin ax)=-\cos ax,\qquad
  H(e^{iax})=-ie^{iax},$$
  $$H\Bigl(\frac{b}{b^2+x^2}\Bigr)=\frac{x}{b^2+x^2},\qquad
  H\Bigl(\frac{x}{b^2+x^2}\Bigr)=-\frac{b}{b^2+x^2},$$
  $$H\mathbf 1_{[a',b']}(x)=\frac1\pi\log\frac{|x-a'|}{|x-b'|}
  \quad(a'<b',\ x\ne a',b'),\qquad
  H\Bigl(\frac{\sin\pi x}{\pi x}\Bigr)=\frac{1-\cos\pi x}{\pi x}.$$
  The trigonometric pairs are understood as limits of symmetric truncations
  or in $\mathcal S'(\mathbb R)$ through the multiplier of item 8.3, since
  bounded functions need not have a Hilbert transform in the sense of item
  8.1; in the same sense $H$ annihilates constants. Further, for
  $\alpha\in\mathbb R\setminus\{0\}$,
  $H\bigl((x+i\alpha)^{-1}\bigr)=-i\,\mathrm{sgn}(\alpha)\,(x+i\alpha)^{-1}$.

* **8.16. Special-function pairs.** Let $a>0$. With Dawson's integral
  $\mathrm{Daw}(x)=e^{-x^2}\int_0^xe^{t^2}\,dt$,
  $$H\bigl(e^{-ax^2}\bigr)=\frac2{\sqrt\pi}\,\mathrm{Daw}(\sqrt a\,x)
  =2\sqrt{\frac a\pi}\,x\;{}_1F_1\bigl(1;\tfrac32;-ax^2\bigr).$$
  With the Struve function $\mathbf H_\nu$,
  $$H\bigl[J_0(a\,\cdot)\bigr](x)=\mathbf H_0(ax),\qquad
  H\bigl[\mathbf H_0(a\,\cdot)\bigr](x)=-J_0(ax),$$
  $$H\bigl[|t|^{-\nu}J_\nu(a|t|)\bigr](x)=\mathrm{sgn}(x)\,|x|^{-\nu}
  \mathbf H_\nu(a|x|)\qquad(\mathrm{Re}\,\nu>-\tfrac12),$$
  and for $-\frac12<\mathrm{Re}\,\nu<\frac12$,
  $$H\bigl[|t|^{\nu}Y_\nu(a|t|)\bigr](x)=-\mathrm{sgn}(x)\,|x|^{\nu}
  J_\nu(a|x|),\qquad H\bigl[\mathrm{sgn}(t)|t|^{\nu}J_\nu(a|t|)\bigr](x)
  =|x|^{\nu}Y_\nu(a|x|).$$
  For the one-sided exponential $f(t)=e^{-at}\mathbf 1_{[0,\infty)}(t)$,
  $$Hf(x)=\frac1\pi e^{-ax}\,\mathrm{Ei}(ax)\ \ (x>0),\qquad
  Hf(x)=-\frac1\pi e^{a|x|}E_1(a|x|)\ \ (x<0),$$
  with $\mathrm{Ei}$ the principal-value exponential integral. For
  $f(t)=\mathbf 1_{[0,\infty)}(t)/(1+t)$ one has $Hf(x)=\log x/(\pi(1+x))$
  for $x>0$.

## 9. The Stieltjes transform and the finite Hilbert transform

The Stieltjes transform of a function on the half-line is a Cauchy
integral with the cut $(-\infty,0]$. It equals the Laplace transform
applied twice. It is inverted by its jump across the cut or by a real
differential formula of Widder. On the half-line it is the Hilbert
transform up to a reflection. The finite Hilbert transform on $(-1,1)$ is
the airfoil operator. It has a one-dimensional null space in $L^p$ for
$p<2$, an explicit one-parameter family of inverses (Tricomi), and simple
eigen-relations between the Chebyshev polynomials of the two kinds.

For $\rho>0$ and a function $f$, locally integrable on $[0,\infty)$, or a
function $\alpha$ of bounded variation on every finite interval, the
**generalized Stieltjes transform** is
$$S_\rho f(s)=\int_0^\infty\frac{f(t)}{(s+t)^\rho}\,dt,\qquad
S_\rho\alpha(s)=\int_0^\infty\frac{d\alpha(t)}{(s+t)^\rho},\qquad
s\in\mathbb C\setminus(-\infty,0],$$
with the principal power and the improper integral $\int_0^\infty$, and
$Sf=S_1f$ is the **Stieltjes transform**. The **finite Hilbert
transform** of $f\in L^p(-1,1)$, $1\le p<\infty$, is
$$\mathcal Tf(x)=\frac1\pi\,\mathrm{p.v.}\!\int_{-1}^{1}\frac{f(y)}{x-y}\,dy,
\qquad-1<x<1,$$
which is $H(f\mathbf 1_{(-1,1)})$ restricted to $(-1,1)$.

* **9.1. Convergence and analyticity.** If the integral defining
  $S_\rho\alpha(s)$ converges at one point $s_0\notin(-\infty,0]$, it
  converges at every $s\in\mathbb C\setminus(-\infty,0]$, uniformly on
  compact subsets. Then $S_\rho\alpha$ is holomorphic there,
  $$\frac{d^k}{ds^k}S_\rho\alpha(s)=(-1)^k(\rho)_k\,S_{\rho+k}\alpha(s),
  \qquad k=0,1,2,\ldots,$$
  and $\alpha(t)=o(t^\rho)$ as $t\to\infty$; conversely
  $\alpha(t)=O(t^{\rho-\delta})$ with $\delta>0$ implies convergence. The
  half-line $(-\infty,0]$ may or may not be singular: $\alpha=\mathbf
  1_{(0,\infty)}$ gives $S_\rho\alpha(s)=s^{-\rho}$, while if $\alpha$ is
  real and nondecreasing and $0$ is a point of increase, then $s=0$ is a
  singular point; the cut can also be a natural boundary.

* **9.2. Iterated Laplace transform.** If $f$ is locally integrable on
  $[0,\infty)$ and $f(t)=O(t^a)$ as $t\to\infty$ for some $a<\rho-1$, then
  for $\mathrm{Re}\,s>0$
  $$S_\rho f(s)=\frac1{\Gamma(\rho)}\int_0^\infty x^{\rho-1}e^{-sx}\,
  \mathcal Lf(x)\,dx;\qquad\text{in particular } Sf=\mathcal L(\mathcal Lf).$$
  More generally, if $S_\rho\alpha(s)$ converges, then
  $S_\rho\alpha(s)=\int_0^\infty x^{\rho-1}g(x)e^{-sx}\,dx$ for
  $\mathrm{Re}\,s>0$ with $g(x)=\Gamma(\rho)^{-1}\int_0^\infty
  e^{-xt}\,d\alpha(t)$. Conversely, if the integral defining $g$ converges
  for every $x>0$, the function so defined for $\mathrm{Re}\,s>0$ is a
  Stieltjes transform throughout $\mathbb C\setminus(-\infty,0]$.

* **9.3. Relations with the Hilbert and Mellin transforms.** Let $f$ vanish
  on $(-\infty,0)$. Then $Sf(x)=-\pi\,Hf(-x)$ for $x>0$ whenever the
  integral converges. For $x>0$, write $Sf(xe^{\pm i\pi})$ for the boundary
  values of $Sf$ at $-x$ from the upper and lower half-planes. At points
  where $Hf(x)$ exists,
  $$Hf(x)=-\frac1{2\pi}\bigl(Sf(xe^{i\pi})+Sf(xe^{-i\pi})\bigr).$$
  For the Mellin transform, if $0<\mathrm{Re}\,s<1$ and the integrals
  converge absolutely,
  $$\mathcal M[Sf](s)=\frac{\pi}{\sin\pi s}\,\mathcal Mf(s),\qquad
  \mathcal M\bigl[Hf|_{(0,\infty)}\bigr](s)=-\cot(\pi s)\,\mathcal Mf(s),$$
  the second because
  $\mathrm{p.v.}\int_0^\infty u^{s-1}(u-1)^{-1}\,du=-\pi\cot\pi s$.

* **9.4. Uniqueness.** If $S_\rho f$ and $S_\rho g$ converge absolutely
  and $S_\rho f=S_\rho g$, then $f=g$ almost everywhere. Moreover, let
  $\alpha$ be of bounded variation on every $[0,R]$, normalized by
  $\alpha(0)=0$ and $\alpha(t)=\frac12(\alpha(t+)+\alpha(t-))$, and let
  $S\alpha$ converge. If $S\alpha(s_0+nl)=0$ for some $s_0,l>0$ and all
  $n=0,1,2,\ldots$, then $\alpha\equiv0$.

* **9.5. Inversion by the jump across the cut.** Let $f$ be integrable on
  $[0,T]$ for every $T>0$, and let $Sf(x)$ converge for $x>0$. Then $Sf$
  exists on $\mathbb C\setminus(-\infty,0]$, and at every $x>0$ where
  $f(x\pm0)$ exist,
  $$\lim_{\varepsilon\to0+}\frac{Sf(-x-i\varepsilon)-Sf(-x+i\varepsilon)}
  {2\pi i}=\frac{f(x+0)+f(x-0)}2 .$$

* **9.6. Widder's real inversion formula.** Under the hypotheses of item
  9.5, at every Lebesgue point $t>0$ of $f$,
  $$f(t)=\lim_{k\to\infty}\frac{(-1)^{k-1}t^{k-1}}{k!\,(k-2)!}\,
  \frac{d^{2k-1}}{dt^{2k-1}}\bigl[t^k\,Sf(t)\bigr],$$
  the limit being taken over $k\ge2$; the expression under the limit
  equals $\frac{(2k-1)!\,t^{k-1}}{k!\,(k-2)!}\int_0^\infty
  \frac{u^kf(u)}{(t+u)^{2k}}\,du$.

* **9.7. Operational rules.** Whenever the transforms on both sides
  converge, for $a>0$:
  $$S[f(at)](z)=Sf(az),\qquad S[f(t-a)\mathbf 1_{[a,\infty)}(t)](z)=
  Sf(z+a),\qquad S[t\,f(t)](z)=-z\,Sf(z)+\int_0^\infty f(t)\,dt,$$
  $$S\Bigl[\frac{f(t)}{t+a}\Bigr](z)=\frac{Sf(z)-Sf(a)}{a-z},\qquad
  S\Bigl[\frac1tf\Bigl(\frac at\Bigr)\Bigr](z)=\frac1z\,Sf\Bigl(\frac az\Bigr).$$
  If $f$ is locally absolutely continuous and $f(t)/t\to0$ as
  $t\to\infty$, then $S[f'](z)=-f(0)/z-\frac{d}{dz}Sf(z)$. For the
  generalized transform, $S_\rho[f(at)](z)=a^{\rho-1}S_\rho f(az)$,
  $S_\rho[tf](z)=S_{\rho-1}f(z)-zS_\rho f(z)$,
  $S_\rho[f'](z)=\rho\,S_{\rho+1}f(z)-z^{-\rho}f(0)$ when
  $f(t)(t+z)^{-\rho}\to0$ as $t\to\infty$, and
  $S_\rho\bigl[\int_0^tf\bigr](z)=(\rho-1)^{-1}S_{\rho-1}f(z)$ for
  $\rho>1$.

* **9.8. Abelian and Tauberian theorems.** Let $\alpha(0)=0$,
  $0<\gamma\le\rho$, and $c=\Gamma(\rho)/(\Gamma(\gamma)\Gamma(\rho-\gamma+1))$.
  If $S_\rho\alpha(s)$ converges for $s>0$, then for every constant $A$
  $$\limsup_{s\to\infty}|s^\gamma S_\rho\alpha(s)-A|\le
  \limsup_{t\to\infty}\Bigl|\frac{\alpha(t)}{ct^{\rho-\gamma}}-A\Bigr|,$$
  and the same holds with $s\to0+$ and $t\to0+$ on both sides. Hence
  $\alpha(t)/(ct^{\rho-\gamma})\to A$ as $t\to\infty$ (or $t\to0+$) implies
  $s^\gamma S_\rho\alpha(s)\to A$ as $s\to\infty$ (or $s\to0+$); for $A\ne0$
  these read $\alpha(t)\sim Act^{\rho-\gamma}$ and $S_\rho\alpha(s)\sim As^{-\gamma}$.
  Also $s^{\rho+n}\frac{d^n}{ds^n}S_\rho\alpha(s)\to(-1)^n(\rho)_n\alpha(0+)$
  as $s\to0+$. Conversely (Tauberian theorem), if $f$ is locally
  integrable on $(0,\infty)$, $Sf$ converges, $f(t)>-K/t$ for $t>0$ with a
  constant $K$, and $s\,Sf(s)\to A$ as $s\to\infty$, then
  $\int_0^\infty f(t)\,dt$ converges and equals $A$.

* **9.9. Asymptotic expansions at infinity.** If the moments
  $m_k=\int_0^\infty t^kf(t)\,dt$, $0\le k\le n$, converge, then for $x>0$
  $$Sf(x)=\sum_{k=0}^{n-1}(-1)^km_k\,x^{-k-1}+\varepsilon_n(x),\qquad
  |\varepsilon_n(x)|\le x^{-n-1}\sup_{t>0}\Bigl|\int_0^ts^nf(s)\,ds\Bigr|.$$
  If instead $f$ is integrable near $0$ and $f(t)\sim\sum_{k\ge0}a_k
  t^{-k-\alpha}$ as $t\to\infty$ with $0<\alpha<1$, put
  $\psi_k(t)=f(t)-\sum_{j<k}a_jt^{-j-\alpha}$ and
  $b_k=\int_0^\infty t^{k-1}\psi_k(t)\,dt$. Then, as $x\to+\infty$,
  $$Sf(x)\sim\frac{\pi}{\sin\pi\alpha}\sum_{k\ge0}(-1)^ka_k\,x^{-k-\alpha}
  -\sum_{k\ge1}(-1)^kb_k\,x^{-k}.$$

* **9.10. Stieltjes transform pairs.** For $z\in\mathbb C\setminus(-\infty,0]$
  with principal powers and logarithms, and $a,k>0$:
  $$S[t^{\beta-1}](z)=\frac{\pi}{\sin\pi\beta}\,z^{\beta-1}\ \
  (0<\mathrm{Re}\,\beta<1),\qquad
  S\Bigl[\frac1{t+a}\Bigr](z)=\frac{\log(z/a)}{z-a},$$
  $$S[e^{-at}](z)=e^{az}E_1(az),\qquad
  S\Bigl[\frac1{t^2+a^2}\Bigr](z)=\frac1{z^2+a^2}
  \Bigl(\frac{\pi z}{2a}-\log\frac za\Bigr),$$
  $$S[\sin(k\sqrt t)](z)=\pi e^{-k\sqrt z},\qquad
  S\Bigl[\frac{\cos(k\sqrt t)}{\sqrt t}\Bigr](z)=\frac{\pi}{\sqrt z}
  e^{-k\sqrt z}.$$
  The value of $\log(z/a)/(z-a)$ at $z=a$ is $1/a$, and the singularities
  at $z=\pm ia$ in the fourth pair are removable.

* **9.11. Generalized Stieltjes transform pairs.** For
  $z\in\mathbb C\setminus(-\infty,0]$, $\rho>0$ and $a>0$,
  $$S_\rho[t^{\beta-1}](z)=\frac{\Gamma(\beta)\Gamma(\rho-\beta)}{\Gamma(\rho)}
  \,z^{\beta-\rho}\quad(0<\mathrm{Re}\,\beta<\rho),\qquad
  S_\rho[e^{-at}](z)=a^{\rho-1}e^{az}\,\Gamma(1-\rho,az),$$
  with the incomplete gamma function $\Gamma(b,w)=\int_w^\infty
  e^{-u}u^{b-1}\,du$, continued analytically. For $\rho=1$ these reduce to
  the first and third pairs of item 9.10.

* **9.12. Finite Hilbert transform: basic values.** For $f\in L^p(-1,1)$,
  $1\le p<\infty$, $\mathcal Tf(x)$ exists for almost every $x$, and for
  $1<p<\infty$, $\mathcal T$ is bounded on $L^p(-1,1)$. For $-1<x<1$,
  $$\mathcal T\bigl[(1-y^2)^{-1/2}\bigr](x)=0,\qquad
  \mathcal T\bigl[(1-y^2)^{1/2}\bigr](x)=x,\qquad
  \mathcal T[1](x)=\frac1\pi\log\frac{1+x}{1-x},$$
  and $\mathcal T[yf](x)=x\,\mathcal Tf(x)-\frac1\pi\int_{-1}^1f(y)\,dy$.
  Since $(1-y^2)^{-1/2}\in L^p(-1,1)$ exactly for $p<2$, $\mathcal T$ is
  not injective on $L^p(-1,1)$ for $1\le p<2$.

* **9.13. Chebyshev and Legendre polynomials.** For $n\ge1$ and $-1<x<1$,
  $$\mathcal T\Bigl[\frac{T_n(y)}{\sqrt{1-y^2}}\Bigr](x)=-U_{n-1}(x),\qquad
  \mathcal T\bigl[\sqrt{1-y^2}\,U_{n-1}(y)\bigr](x)=T_n(x).$$
  For $n\ge0$ the Ferrers function of the second kind is a finite Hilbert
  transform (F. Neumann):
  $$\mathsf Q_n(x)=\frac12\,\mathrm{p.v.}\!\int_{-1}^1\frac{P_n(t)}{x-t}\,dt
  =\frac\pi2\,\mathcal T[P_n](x),\qquad
  Q_n(z)=\frac12\int_{-1}^1\frac{P_n(t)}{z-t}\,dt\ \ (z\notin[-1,1]),$$
  and $\mathsf Q_n=\frac12(Q_n(x+i0)+Q_n(x-i0))=\frac12P_n(x)\log\frac{1+x}{1-x}
  -W_{n-1}(x)$ with $W_{n-1}=\sum_{j=1}^nP_{j-1}P_{n-j}/j$. If $p$ is a
  polynomial of degree at most $k$, then
  $\mathcal T[p\,P_k]=\frac2\pi\,p\,\mathsf Q_k$.

* **9.14. Tricomi's identity on the interval.** If $\varphi_1\in
  L^{p_1}(-1,1)$ and $\varphi_2\in L^{p_2}(-1,1)$ with $p_1,p_2>1$ and
  $1/p_1+1/p_2<1$, then almost everywhere on $(-1,1)$
  $$\mathcal T\bigl(\varphi_1\,\mathcal T\varphi_2+\varphi_2\,\mathcal
  T\varphi_1\bigr)=\mathcal T\varphi_1\,\mathcal T\varphi_2-\varphi_1\varphi_2.$$

* **9.15. Inversion of the airfoil equation (Tricomi).** Let $g\in
  L^q(-1,1)$ with $q>4/3$. For every constant $C$,
  $$f(x)=\frac{C}{\sqrt{1-x^2}}-\frac1{\pi\sqrt{1-x^2}}\,\mathrm{p.v.}\!
  \int_{-1}^1\frac{\sqrt{1-s^2}\,g(s)}{x-s}\,ds$$
  lies in $L^p(-1,1)$ for every $1<p<4/3$ and solves $\mathcal Tf=g$.
  Conversely, if $f\in L^p(-1,1)$ for some $p>1$ solves $\mathcal Tf=g$,
  then $f$ has this form with $C=\frac1\pi\int_{-1}^1f$. Equivalent forms
  of the same one-parameter family, with the constant redefined, are
  $$f(x)=\frac{C'}{\sqrt{1-x^2}}-\frac1\pi\sqrt{\frac{1+x}{1-x}}\,
  \mathrm{p.v.}\!\int_{-1}^1\sqrt{\frac{1-y}{1+y}}\,\frac{g(y)}{x-y}\,dy,
  \qquad
  f(x)=\frac{C''}{\sqrt{1-x^2}}-\frac1\pi\sqrt{\frac{1-x}{1+x}}\,
  \mathrm{p.v.}\!\int_{-1}^1\sqrt{\frac{1+y}{1-y}}\,\frac{g(y)}{x-y}\,dy;$$
  the choice $C'=0$, respectively $C''=0$, selects the solution that is
  bounded near $x=-1$, respectively near $x=1$, when $g$ is Hölder
  continuous on $[-1,1]$. If the solution $f$ lies in $L^p(-1,1)$ for some
  $p>2$, then necessarily $\int_{-1}^1g(y)(1-y^2)^{-1/2}\,dy=0$ and
  $$f(x)=-\frac{\sqrt{1-x^2}}{\pi}\,\mathrm{p.v.}\!\int_{-1}^1
  \frac{g(y)}{(x-y)\sqrt{1-y^2}}\,dy .$$
  In particular $\mathcal T$ is injective on $L^p(-1,1)$ for $p\ge2$.

* **9.16. Dispersion relations.** Let $F\in L^2(\mathbb R)$ satisfy the
  equivalent conditions of item 8.8, and suppose
  $F(-x)=\overline{F(x)}$, so that $u=\mathrm{Re}\,F$ is even and
  $v=\mathrm{Im}\,F$ is odd. Then for almost every $x>0$
  $$v(x)=\frac{2x}{\pi}\,\mathrm{p.v.}\!\int_0^\infty\frac{u(y)}{x^2-y^2}\,dy,
  \qquad u(x)=-\frac2\pi\,\mathrm{p.v.}\!\int_0^\infty\frac{y\,v(y)}{x^2-y^2}
  \,dy,$$
  the Kramers–Kronig relations in the present sign convention. If moreover
  $G$ is the holomorphic extension of item 8.8 and $G(z)\to0$ as
  $|z|\to\infty$ in the closed upper half-plane, then on the imaginary
  axis $G(i\xi)=\frac2\pi\int_0^\infty\frac{\omega\,v(\omega)}{\omega^2+
  \xi^2}\,d\omega$ for $\xi>0$.

## 10. The Hankel transform

The Hankel transform of order $\nu$ diagonalizes the Bessel operator
$f''+r^{-1}f'-\nu^2r^{-2}f$ on the half-line and is the radial part of the
Fourier transform in several variables. Throughout this section
$$\mathcal H_\nu f(k)=\int_0^\infty f(r)\,J_\nu(kr)\,r\,dr,\qquad k>0,$$
with real order $\nu\ge-\tfrac12$ unless a wider range is stated. The
symmetric form $h_\nu g(k)=\int_0^\infty g(r)\,(kr)^{1/2}J_\nu(kr)\,dr$, used by
Oberhettinger and by Upadhyay–Maurya, is related to it by
$h_\nu g(k)=k^{1/2}\,\mathcal H_\nu[r^{-1/2}g](k)$. The transform is
self-reciprocal. The section collects the inversion, Parseval and Plancherel
theorems, the operational rules, the classical exponential and
discontinuous Bessel integrals, the Hankel convolution, and the finite
Hankel transform.

* **10.1. Definition and boundedness.** Let $\nu\ge-\tfrac12$ and let $f$ be
  measurable on $(0,\infty)$ with $r^{1/2}f\in L^1(0,\infty)$. Then
  $\mathcal H_\nu f(k)$ converges absolutely for every $k>0$. Since
  $|x^{1/2}J_\nu(x)|\le A_\nu$ for $x>0$, the transform satisfies
  $|\mathcal H_\nu f(k)|\le A_\nu k^{-1/2}\int_0^\infty r^{1/2}|f(r)|\,dr$, and
  it is a continuous function of $k>0$. The order-zero transform is the
  two-dimensional Fourier transform of a circularly symmetric function
  (item 10.7), and orders $\nu=n/2-1$ arise in dimension $n$.

* **10.2. Hankel inversion theorem.** Let $\nu\ge-\tfrac12$, let
  $r^{1/2}f\in L^1(0,\infty)$, and let $f$ be of bounded variation in a
  neighbourhood of a point $r_0>0$. Then
  $$\lim_{K\to\infty}\int_0^K \mathcal H_\nu f(k)\,J_\nu(kr_0)\,k\,dk
  =\tfrac12\bigl[f(r_0+)+f(r_0-)\bigr].$$
  In particular $\mathcal H_\nu\mathcal H_\nu f=f$ at every continuity
  point, so the inverse transform is given by the same formula as the direct
  one. Equivalently, Hankel's repeated integral
  $\int_0^\infty k\,J_\nu(kr)\,dk\int_0^\infty f(\rho)J_\nu(k\rho)\rho\,d\rho$
  equals $\tfrac12[f(r+)+f(r-)]$ under these hypotheses.

* **10.3. Parseval relation.** Let $\nu\ge-\tfrac12$, let
  $r^{1/2}f\in L^1(0,\infty)$ and $k^{1/2}G\in L^1(0,\infty)$, and put
  $g=\mathcal H_\nu G$. Then
  $$\int_0^\infty f(r)\,g(r)\,r\,dr=\int_0^\infty \mathcal H_\nu f(k)\,G(k)\,k\,dk.$$
  If $f,g\in L^2((0,\infty),r\,dr)$, with $\mathcal H_\nu$ the $L^2$ transform of item 10.4, then
  $\int_0^\infty f(r)g(r)\,r\,dr=\int_0^\infty
  \mathcal H_\nu f(k)\,\mathcal H_\nu g(k)\,k\,dk$.

* **10.4. Plancherel theorem.** Let $\nu\ge-\tfrac12$. For
  $f\in L^2((0,\infty),r\,dr)$ the truncated integrals
  $\int_0^N f(r)J_\nu(kr)\,r\,dr$ converge in $L^2((0,\infty),k\,dk)$ as
  $N\to\infty$. The limit $\mathcal H_\nu f$ satisfies
  $\int_0^\infty|\mathcal H_\nu f(k)|^2k\,dk=\int_0^\infty|f(r)|^2r\,dr$, and
  $\mathcal H_\nu$ is a unitary involution of $L^2((0,\infty),r\,dr)$. It agrees
  with the integral of item 10.1 when $r^{1/2}f\in L^1$ as well.

* **10.5. Elementary operational rules.** Let the transforms below exist.
  For $a>0$, $\mathcal H_\nu[f(ar)](k)=a^{-2}\,\mathcal H_\nu f(k/a)$. For
  $\nu\ne0$,
  $$\frac{2\nu}{k}\,\mathcal H_\nu[r^{-1}f](k)
  =\mathcal H_{\nu-1}f(k)+\mathcal H_{\nu+1}f(k).$$
  If moreover $f$ is differentiable and $r f(r)J_\nu(kr)\to0$ as $r\to0+$ and
  as $r\to\infty$, then for $\nu\ne0$
  $$\mathcal H_\nu[f'](k)=\frac{k}{2\nu}\Bigl[(\nu-1)\,\mathcal H_{\nu+1}f(k)
  -(\nu+1)\,\mathcal H_{\nu-1}f(k)\Bigr],$$
  and $\mathcal H_1[f'](k)=-k\,\mathcal H_0f(k)$. There is no simple shift
  rule, because the addition theorem for $J_\nu$ is not multiplicative.

* **10.6. Transform of the Bessel operator.** Let $f\in C^2(0,\infty)$ and
  let $\mathcal H_\nu$ of $f$ and of
  $\Delta_\nu f=f''+r^{-1}f'-\nu^2r^{-2}f$ exist. If the boundary term
  $r\bigl[f'(r)J_\nu(kr)-k\,f(r)J_\nu'(kr)\bigr]$ tends to $0$ as $r\to0+$
  and as $r\to\infty$, then
  $$\mathcal H_\nu[\Delta_\nu f](k)=-k^2\,\mathcal H_\nu f(k).$$
  For $\nu=0$, or $\nu\ge1$ with $f$ bounded near $0$, it suffices that
  $rf'(r)$ and $rf(r)$ tend to $0$ at both ends.

* **10.7. Fourier transform of radial functions.** Let $n\ge2$ and let
  $f(x)=f_0(|x|)$ with $f\in L^1(\mathbb R^n)$. Then $\hat f$ is radial and
  $$\hat f(\xi)=\frac{2\pi}{|\xi|^{(n-2)/2}}\int_0^\infty f_0(r)\,
  J_{n/2-1}(2\pi r|\xi|)\,r^{n/2}\,dr
  =2\pi\rho^{1-n/2}\,\mathcal H_{n/2-1}\bigl[r^{n/2-1}f_0\bigr](2\pi\rho),$$
  where $\rho=|\xi|>0$. The surface measure $\sigma$ on $S^{n-1}$ has
  $\hat\sigma(\xi)=2\pi|\xi|^{1-n/2}J_{n/2-1}(2\pi|\xi|)$. For $n=2$ the
  formula is $\hat f(\xi)=2\pi\,\mathcal H_0f_0(2\pi|\xi|)$. More generally,
  in the plane, if $F(r\cos\theta,r\sin\theta)=e^{im\theta}f(r)$ with $m\in\mathbb Z$
  and $\int_0^\infty|f(r)|\,r\,dr<\infty$, then
  $\hat F(\rho\cos\phi,\rho\sin\phi)=2\pi(-i)^me^{im\phi}\,\mathcal H_mf(2\pi\rho)$,
  with $\mathcal H_{-m}=(-1)^m\mathcal H_m$.

* **10.8. Exponentials.** Let $\mathrm{Re}\,a>0$, written with the
  principal square root. For $\mathrm{Re}\,\nu>-1$,
  $$\mathcal H_\nu[r^{-1}e^{-ar}](k)=\frac{k^\nu}{\sqrt{a^2+k^2}\,
  \bigl(a+\sqrt{a^2+k^2}\bigr)^{\nu}},\qquad
  \mathcal H_\nu[r^{\nu}e^{-ar}](k)=\frac{2^{\nu+1}\Gamma(\nu+\frac32)\,a\,k^\nu}
  {\sqrt\pi\,(a^2+k^2)^{\nu+3/2}}.$$
  In particular $\mathcal H_0[r^{-1}e^{-ar}](k)=(a^2+k^2)^{-1/2}$,
  $\mathcal H_0[e^{-ar}](k)=a(a^2+k^2)^{-3/2}$,
  $\mathcal H_1[e^{-ar}](k)=k(a^2+k^2)^{-3/2}$ and
  $\mathcal H_1[r^{-1}e^{-ar}](k)=k^{-1}\bigl[1-a(a^2+k^2)^{-1/2}\bigr]$.
  More generally, for $a>0$ and $\mathrm{Re}\,(\mu+\nu)>-1$,
  $$\mathcal H_\nu[r^{\mu-1}e^{-ar}](k)=\Gamma(\mu+\nu+1)\,
  (a^2+k^2)^{-(\mu+1)/2}\,\mathsf P_\mu^{-\nu}\!\bigl(a(a^2+k^2)^{-1/2}\bigr),$$
  with the Ferrers function $\mathsf P_\mu^{-\nu}$ on $(0,1)$.

* **10.9. Gaussians (Weber's first exponential integral).** Let
  $\mathrm{Re}\,a>0$. For $\mathrm{Re}\,\nu>-1$,
  $$\mathcal H_\nu[r^\nu e^{-ar^2}](k)=\frac{k^\nu}{(2a)^{\nu+1}}\,e^{-k^2/(4a)},$$
  so $r^\nu e^{-r^2/2}$ is self-reciprocal under $\mathcal H_\nu$, and
  $\mathcal H_0[e^{-ar^2}](k)=(2a)^{-1}e^{-k^2/(4a)}$. For
  $\mathrm{Re}\,(\mu+\nu)>-1$,
  $$\mathcal H_\nu[r^{\mu-1}e^{-ar^2}](k)=
  \frac{\Gamma(\frac{\mu+\nu+1}2)\,k^\nu}{2^{\nu+1}a^{(\mu+\nu+1)/2}\,
  \Gamma(\nu+1)}\;{}_1F_1\!\Bigl(\frac{\mu+\nu+1}2;\nu+1;-\frac{k^2}{4a}\Bigr),$$
  with principal powers of $a$. The case $\mu=0$ is
  $\int_0^\infty e^{-ar^2}J_\nu(kr)\,dr=\frac12\sqrt{\pi/a}\,
  e^{-k^2/(8a)}I_{\nu/2}\bigl(k^2/(8a)\bigr)$.

* **10.10. Truncated powers (Sonine's first finite integral).** Let $a>0$,
  $\mathrm{Re}\,\nu>-1$ and $\mathrm{Re}\,\mu>-1$. Then
  $$\mathcal H_\nu\bigl[r^\nu(a^2-r^2)^{\mu}\mathbf 1_{(0,a)}(r)\bigr](k)
  =2^{\mu}\Gamma(\mu+1)\,a^{\nu+\mu+1}k^{-\mu-1}J_{\nu+\mu+1}(ak).$$
  The case $\mu=0$ is
  $\mathcal H_\nu[r^\nu\mathbf 1_{(0,a)}](k)=a^{\nu+1}k^{-1}J_{\nu+1}(ak)$, so
  $\mathcal H_0[\mathbf 1_{(0,a)}](k)=a\,k^{-1}J_1(ak)$. The case
  $\mu=-\tfrac12$ gives
  $\mathcal H_\nu[r^\nu(a^2-r^2)^{-1/2}\mathbf 1_{(0,a)}](k)=
  \sqrt{\pi/(2k)}\,a^{\nu+1/2}J_{\nu+1/2}(ak)$. With item 10.7, the unit ball
  $B$ of $\mathbb R^n$ has $\widehat{\mathbf 1_B}(\xi)=|\xi|^{-n/2}J_{n/2}(2\pi|\xi|)$,
  and for $\mathrm{Re}\,\lambda>-1$ the function
  $(1-|\xi|^2)^\lambda_+$ has inverse Fourier transform
  $\Gamma(\lambda+1)\pi^{-\lambda}|x|^{-n/2-\lambda}J_{n/2+\lambda}(2\pi|x|)$.

* **10.11. Sonine's discontinuous integral.** Let $a>0$, $k>0$, $k\ne a$, and
  $-1<\mathrm{Re}\,\nu<\mathrm{Re}\,\mu$. Then
  $$\mathcal H_\nu\bigl[r^{\nu-\mu}J_\mu(ar)\bigr](k)=
  \begin{cases}\dfrac{k^\nu(a^2-k^2)^{\mu-\nu-1}}{2^{\mu-\nu-1}\Gamma(\mu-\nu)\,a^\mu},
  &0<k<a,\\[1ex] 0,&k>a.\end{cases}$$
  It is the inverse, by item 10.2, of the case $\mu\mapsto\mu-\nu-1$ of
  item 10.10. Special cases are
  $\mathcal H_\nu[r^{-1}J_{\nu+1}(ar)](k)=a^{-\nu-1}k^\nu\mathbf 1_{(0,a)}(k)$
  for $\mathrm{Re}\,\nu>-1$ and
  $\mathcal H_0[r^{-1}\sin ar](k)=(a^2-k^2)^{-1/2}\mathbf 1_{(0,a)}(k)$. The
  companion evaluation
  $\mathcal H_1[r^{-1}\sin ar](k)=a\,k^{-1}(k^2-a^2)^{-1/2}\mathbf 1_{(a,\infty)}(k)$
  lies outside the range $\mathrm{Re}\,\nu<\mathrm{Re}\,\mu$; it is a case of item 10.12.
  The integral converges absolutely at infinity exactly when
  $\mathrm{Re}\,(\mu-\nu)>1$; the three evaluations above converge only
  conditionally.

* **10.12. Weber–Schafheitlin discontinuous integral.** Let $0<b<a$ and
  $\mathrm{Re}\,(\mu+\nu+1)>\mathrm{Re}\,\lambda>-1$. Then
  $$\int_0^\infty\frac{J_\mu(at)J_\nu(bt)}{t^\lambda}\,dt=
  \frac{b^\nu\,\Gamma(\frac{\mu+\nu-\lambda+1}2)}{2^\lambda a^{\nu-\lambda+1}
  \Gamma(\frac{\mu-\nu+\lambda+1}2)\Gamma(\nu+1)}\,
  {}_2F_1\!\Bigl(\frac{\mu+\nu-\lambda+1}2,\frac{\nu-\mu-\lambda+1}2;\nu+1;
  \frac{b^2}{a^2}\Bigr).$$
  For $0<a<b$ interchange $(a,\mu)$ and $(b,\nu)$. The case
  $\lambda=\mu-\nu-1$ is item 10.11. The case $\mu=\nu$, $\lambda=1$ is
  $$\int_0^\infty J_\nu(ar)J_\nu(kr)\,\frac{dr}{r}=\frac1{2\nu}
  \Bigl(\frac{\min(a,k)}{\max(a,k)}\Bigr)^{\nu},\qquad\nu>0,$$
  and the Parseval relation applied to item 10.10 with $\mu=0$ gives
  $\int_0^\infty k^{-1}J_{\nu+1}(ak)J_{\nu+1}(bk)\,dk=
  \frac1{2(\nu+1)}(a/b)^{\nu+1}$ for $0<a<b$, $\nu>-1$.

* **10.13. Powers and the Mellin transform.** The Hankel transform of a
  product with a power is a Mellin transform:
  $\mathcal H_\nu[r^{s-2}f(r)](k)=\mathcal M[f(r)J_\nu(kr)](s)$ whenever either
  side converges. In particular, for $-1-\mathrm{Re}\,\nu<
  \mathrm{Re}\,s<\frac12$, as an improper integral at infinity,
  $$\mathcal H_\nu[r^{s-1}](k)=\int_0^\infty r^{s}J_\nu(kr)\,dr=
  \frac{2^s\,\Gamma(\frac{s+\nu+1}2)}{k^{s+1}\,\Gamma(\frac{\nu-s+1}2)}.$$
  The integral converges absolutely only for
  $-1-\mathrm{Re}\,\nu<\mathrm{Re}\,s<-\tfrac12$. For
  $\mathrm{Re}\,a>0$, also $\mathcal H_\nu[e^{-ar}f(r)](k)=
  \mathcal L[rf(r)J_\nu(kr)](a)$.

* **10.14. Hankel translation and convolution.** Let $\nu>-\tfrac12$. Put
  $\mathfrak j_\nu(z)=\Gamma(\nu+1)(2/z)^\nu J_\nu(z)$, so
  $\mathfrak j_\nu(0)=1$, and
  $dm_\nu(r)=r^{2\nu+1}dr/(2^\nu\Gamma(\nu+1))$ on $(0,\infty)$. The normalized
  transform $\tilde f(k)=\int_0^\infty f(r)\,\mathfrak j_\nu(kr)\,dm_\nu(r)$
  equals $k^{-\nu}\mathcal H_\nu[r^\nu f](k)$. For $x,y,z>0$ let
  $$D_\nu(x,y,z)=\frac{2^{3\nu-1}\Gamma(\nu+1)^2}{\Gamma(\nu+\frac12)\sqrt\pi}\,
  (xyz)^{-2\nu}\,\Delta(x,y,z)^{2\nu-1},$$
  where $\Delta(x,y,z)$ is the area of the triangle with sides $x,y,z$ when
  $|x-y|<z<x+y$, and $D_\nu=0$ otherwise. Then $D_\nu\ge0$ is symmetric,
  $\int_0^\infty D_\nu(x,y,z)\,dm_\nu(z)=1$, and the product formula
  $\int_0^\infty\mathfrak j_\nu(zt)D_\nu(x,y,z)\,dm_\nu(z)=
  \mathfrak j_\nu(xt)\mathfrak j_\nu(yt)$ holds. The Hankel convolution
  $(f\#g)(x)=\iint D_\nu(x,y,z)f(z)g(y)\,dm_\nu(z)\,dm_\nu(y)$ satisfies, for
  $f,g\in L^1(dm_\nu)$, $\|f\#g\|_1\le\|f\|_1\|g\|_1$ and
  $\widetilde{f\#g}=\tilde f\,\tilde g$. Young's inequality
  $\|f\#g\|_r\le\|f\|_p\|g\|_q$ holds for $1/r=1/p+1/q-1$, in
  $L^p(dm_\nu)$ norms.

* **10.15. Finite Hankel transform.** Let $\nu>-\tfrac12$, $a>0$, and let
  $0<j_{\nu,1}<j_{\nu,2}<\cdots$ be the positive zeros of $J_\nu$; put
  $k_i=j_{\nu,i}/a$. The functions $J_\nu(k_ir)$ are orthogonal on $(0,a)$
  with weight $r$, and $\int_0^ar\,J_\nu(k_ir)^2\,dr=\frac{a^2}2J_{\nu+1}(ak_i)^2$.
  The finite Hankel transform is
  $\mathcal H_{\nu,a}f(k_i)=\int_0^af(r)J_\nu(k_ir)\,r\,dr$. Suppose $f$ is
  piecewise continuous on $(0,a)$, of bounded variation on every
  $[r_1,r_2]\subset(0,a)$, and $\int_0^ar^{1/2}|f(r)|\,dr<\infty$. Then for
  $0<r<a$
  $$\frac2{a^2}\sum_{i=1}^\infty\mathcal H_{\nu,a}f(k_i)\,
  \frac{J_\nu(k_ir)}{J_{\nu+1}(ak_i)^2}=\tfrac12\bigl[f(r+)+f(r-)\bigr]$$
  (the Fourier–Bessel series). If $\nu\ge0$, $f\in C^2(0,a]$, $f$ and $rf'$ are
  bounded near $0$, and $\mathcal H_{\nu,a}[\Delta_\nu f](k_i)$ converges
  absolutely, then
  $\mathcal H_{\nu,a}[\Delta_\nu f](k_i)=-k_i^2\,\mathcal H_{\nu,a}f(k_i)
  +a\,k_i\,f(a)\,J_{\nu+1}(ak_i)$.

## 11. The Kontorovich–Lebedev transform

The Kontorovich–Lebedev transform is an index transform: it integrates
against the Macdonald function $K_{i\tau}$ as a function of its argument,
and it is inverted by an integral over the imaginary order. Throughout this
section
$$\mathcal Kf(\tau)=\int_0^\infty f(x)\,K_{i\tau}(x)\,dx,\qquad\tau\ge0,$$
which is even in $\tau$. Sneddon and Davies transform with the measure
$dx/x$, that is, they use $\mathcal K[x^{-1}f]$. Lebedev's symmetric
statement uses $\mathcal K[x^{-1/2}f]$. Oberhettinger tabulates the reverse
direction $\int_0^\infty g(\tau)K_{i\tau}(y)\,d\tau$. The weighted spaces are
$L_{\nu,p}=\{f:\int_0^\infty|f(x)|^px^{\nu p-1}dx<\infty\}$, so that
$L_{1,2}=L^2((0,\infty),x\,dx)$. The section covers the kernel, Lebedev's
inversion theorem, the $L^p$ and $L^2$ theory, the composition structure
with the Laplace, Fourier and Mellin transforms, and exact pairs. It closes
with the Lebedev–Skalskaya transforms with kernels $\mathrm{Re}\,K_{1/2+i\tau}$
and $\mathrm{Im}\,K_{1/2+i\tau}$.

* **11.1. The kernel.** For $x>0$ and real $\tau$, $K_{i\tau}(x)$ is real,
  even in $\tau$, solves $x^2y''+xy'-(x^2-\tau^2)y=0$, and
  $$K_{i\tau}(x)=\int_0^\infty e^{-x\cosh u}\cos(\tau u)\,du
  =\frac12\int_{i\delta-\infty}^{i\delta+\infty}e^{-x\cosh\beta+i\tau\beta}\,d\beta,
  \qquad0\le\delta<\tfrac\pi2.$$
  Consequently $|K_{i\tau}(x)|\le e^{-\delta\tau}K_0(x\cos\delta)$ for
  $\tau\ge0$, $x>0$ and $0\le\delta<\pi/2$. The conditionally convergent
  representations
  $\cosh(\frac{\pi\tau}2)K_{i\tau}(x)=\int_0^\infty\cos(x\sinh u)\cos(\tau u)\,du$
  and
  $\sinh(\frac{\pi\tau}2)K_{i\tau}(x)=\int_0^\infty\sin(x\sinh u)\sin(\tau u)\,du$
  also hold for $x>0$.

* **11.2. Existence, smoothness and decay.** Let $f\in L_{\nu,p}$ with
  $\nu<1$ and $p\ge1$. Then $\mathcal Kf(\tau)$ converges absolutely and
  uniformly in $\tau$, $|\mathcal Kf(\tau)|\le C\|f\|_{L_{\nu,p}}$, and
  $\mathcal Kf$ is infinitely differentiable on $[0,\infty)$ with each
  derivative bounded by a multiple of $\|f\|_{L_{\nu,p}}$. Moreover, for
  $0\le\delta<\pi/2$,
  $$|\mathcal Kf(\tau)|\le e^{-\delta\tau}\int_0^\infty K_0(y\cos\delta)\,|f(y)|\,dy
  \le C_\delta\,e^{-\delta\tau}\|f\|_{L_{\nu,p}},$$
  so $\mathcal Kf\in L^r(0,\infty)$ for every $r\ge1$. In particular
  $\int_0^\infty|f(x)|K_0(x)\,dx<\infty$ already makes $\mathcal Kf$ continuous
  and bounded.

* **11.3. Lebedev's inversion theorem.** Let $\varphi$ be piecewise
  continuous on $(0,\infty)$ and of bounded variation on every compact
  subinterval, and suppose
  $\int_0^{1/2}|\varphi(x)|\log(1/x)\,dx<\infty$ and
  $\int_{1/2}^\infty x^{1/2}|\varphi(x)|\,dx<\infty$. Then at every $x>0$
  $$\frac2{\pi^2x}\int_0^\infty\tau\sinh(\pi\tau)\,K_{i\tau}(x)\,
  \mathcal K\varphi(\tau)\,d\tau=\tfrac12\bigl[\varphi(x+)+\varphi(x-)\bigr],$$
  where the outer integral is the limit of $\int_0^T$ as $T\to\infty$. In
  Lebedev's symmetric form, with $f(x)=x^{1/2}\varphi(x)$, this reads
  $f(x)=\frac2{\pi^2}\int_0^\infty\tau\sinh(\pi\tau)\frac{K_{i\tau}(x)}{\sqrt x}
  \,d\tau\int_0^\infty f(\xi)\frac{K_{i\tau}(\xi)}{\sqrt\xi}\,d\xi$ at points of
  continuity.

* **11.4. Inversion in $L_{\nu,p}$ and uniqueness.** For
  $0<\varepsilon<\pi$ define
  $$(I_\varepsilon g)(x)=\frac2{\pi^2x^{1-\varepsilon}}\int_0^\infty
  \tau\sinh((\pi-\varepsilon)\tau)\,K_{i\tau}(x)\,g(\tau)\,d\tau.$$
  If $g=\mathcal Kf$ with $f\in L_{\nu,p}$, $\nu<1$, $1\le p\le\infty$, then
  $$(I_\varepsilon g)(x)=\frac{x^\varepsilon\sin\varepsilon}{\pi}\int_0^\infty
  \frac{K_1(R)}{R}\,y\,f(y)\,dy,\qquad R=(x^2+y^2-2xy\cos\varepsilon)^{1/2}.$$
  If $0<\nu<1$ and $1\le p<\infty$, then $I_\varepsilon\mathcal Kf\to f$ in
  $L_{\nu,p}$ and almost everywhere as $\varepsilon\to0+$. In particular
  $\mathcal Kf=0$ implies $f=0$ almost everywhere. A function $g$ is
  $\mathcal Kf$ for some $f\in L_{\nu,p}$ ($0<\nu<1$, $1\le p<\infty$) if and
  only if $g\in L^r(0,\infty)$ for some $r\ge1$ and
  $\lim_{\varepsilon\to0+}I_\varepsilon g$ exists in $L_{\nu,p}$.

* **11.5. Parseval relation and Plancherel theorem.** For
  $f\in L^2((0,\infty),x\,dx)$ the truncated integrals
  $\int_{1/N}^Nf(x)K_{i\tau}(x)\,dx$ converge as $N\to\infty$ in
  $L^2\bigl((0,\infty),\frac2{\pi^2}\tau\sinh(\pi\tau)\,d\tau\bigr)$. The limit
  $\mathcal Kf$ satisfies
  $$\int_0^\infty x\,f(x)\,\overline{g(x)}\,dx=\frac2{\pi^2}\int_0^\infty
  \tau\sinh(\pi\tau)\,\mathcal Kf(\tau)\,\overline{\mathcal Kg(\tau)}\,d\tau,$$
  and $\mathcal K$ maps $L^2((0,\infty),x\,dx)$ isometrically onto
  $L^2\bigl((0,\infty),\frac2{\pi^2}\tau\sinh(\pi\tau)\,d\tau\bigr)$. The inverse
  is the limit in $L^2((0,\infty),x\,dx)$ of
  $\frac2{\pi^2x}\int_0^N\tau\sinh(\pi\tau)K_{i\tau}(x)\,\mathcal Kf(\tau)\,d\tau$.
  The Parseval relation holds pointwise (as absolutely convergent integrals)
  when $g\in L^1((0,\infty),K_0(x\cos\delta)\,dx)$ and
  $\mathcal Kf\in L^1((0,\infty),\tau e^{(\pi-\delta)\tau}d\tau)$ for some
  $\delta\in[0,\pi/2)$. In the measure $dx/x$ of Sneddon it reads
  $\int_0^\infty x^{-1}f\,\overline{g}\,dx=\frac2{\pi^2}\int_0^\infty\tau\sinh(\pi\tau)
  \,\mathcal K[x^{-1}f]\,\overline{\mathcal K[x^{-1}g]}\,d\tau$.

* **11.6. Index integrals of Macdonald type.** For $x,y>0$ and
  $|\alpha|<\pi$,
  $$\int_0^\infty K_{i\tau}(x)K_{i\tau}(y)\cosh(\alpha\tau)\,d\tau=
  \frac\pi2K_0\bigl((x^2+y^2+2xy\cos\alpha)^{1/2}\bigr),$$
  and differentiating in $\alpha$,
  $$\int_0^\infty\tau\sinh(\alpha\tau)K_{i\tau}(x)K_{i\tau}(y)\,d\tau=
  \frac{\pi xy\sin\alpha}2\,\frac{K_1(R)}R,\qquad R=(x^2+y^2+2xy\cos\alpha)^{1/2}.$$
  The case $\alpha=0$ gives $\int_0^\infty K_{i\tau}(x)K_{i\tau}(y)\,d\tau=
  \frac\pi2K_0(x+y)$. By Fourier cosine inversion,
  $K_{i\tau}(x)K_{i\tau}(y)=\int_0^\infty K_0\bigl((x^2+y^2+2xy\cosh\xi)^{1/2}\bigr)
  \cos(\xi\tau)\,d\xi$.

* **11.7. Composition with the Laplace and Fourier cosine transforms.** Let
  $f\in L_{\nu,p}$ with $\nu<1$, $p\ge1$. Then
  $$\mathcal Kf(\tau)=\int_0^\infty\cos(\tau u)\,(\mathcal Lf)(\cosh u)\,du,$$
  with all integrals absolutely convergent. For $\alpha>0$ the Laplace
  transform of the kernel is
  $$\int_0^\infty e^{-x\cosh\alpha}K_{i\tau}(x)\,dx=
  \frac{\pi\sin(\alpha\tau)}{\sinh\alpha\,\sinh(\pi\tau)},$$
  equivalently $\mathcal L^{-1}\bigl[\sin(\tau\cosh^{-1}p)/\sqrt{p^2-1}\bigr](x)
  =\pi^{-1}\sinh(\pi\tau)K_{i\tau}(x)$.

* **11.8. Mellin transform structure.** For $\mathrm{Re}\,s>0$,
  $$\int_0^\infty K_{i\tau}(x)\,x^{s-1}\,dx=2^{s-2}\,
  \Gamma\Bigl(\frac{s+i\tau}2\Bigr)\Gamma\Bigl(\frac{s-i\tau}2\Bigr).$$
  Hence, for $f\in L_{\nu,p}$ with $1\le p\le2$ and $\nu<1$, the
  Mellin–Parseval formula gives
  $$\mathcal Kf(\tau)=\frac1{2\pi i}\int_{\nu-i\infty}^{\nu+i\infty}
  2^{-1-s}\,\Gamma\Bigl(\frac{1-s+i\tau}2\Bigr)\Gamma\Bigl(\frac{1-s-i\tau}2\Bigr)
  \,\mathcal Mf(s)\,ds,$$
  both integrals converging absolutely. Replacing the gamma product by
  other ratios of gamma functions generates the general index transforms
  of Kontorovich–Lebedev type.

* **11.9. Exponential pairs.** For $0<|\theta|<\pi$,
  $$\int_0^\infty e^{-x\cos\theta}K_{i\tau}(x)\,dx=
  \frac{\pi\sinh(\theta\tau)}{\sin\theta\,\sinh(\pi\tau)},$$
  with limit $\pi\tau/\sinh(\pi\tau)$ at $\theta=0$; the case
  $\cos\theta=\cosh\alpha$ is item 11.7. By item 11.3 this is equivalent to
  Lebedev's expansion
  $$x\,e^{-x\cos\theta}=\frac2{\pi\sin\theta}\int_0^\infty\tau
  \sinh(\theta\tau)\,K_{i\tau}(x)\,d\tau,\qquad x>0,\ 0<|\theta|<\pi/2.$$
  The plane-wave expansion is
  $e^{-x\cos\phi}=\frac2\pi\int_0^\infty\cosh(\phi\tau)K_{i\tau}(x)\,d\tau$ for
  $|\phi|<\pi/2$.

* **11.10. Index integrals with trigonometric weights.** For $x>0$ and real
  $a$,
  $$\int_0^\infty\cos(a\tau)K_{i\tau}(x)\,d\tau=\frac\pi2e^{-x\cosh a},\qquad
  \int_0^\infty\tau\sin(a\tau)K_{i\tau}(x)\,d\tau=\frac\pi2\,x\sinh a\,e^{-x\cosh a}.$$
  For $|b|<\pi/2$,
  $$\int_0^\infty\sin(a\tau)\sinh(b\tau)K_{i\tau}(x)\,d\tau=\frac\pi2
  e^{-x\cos b\cosh a}\sin(x\sin b\sinh a),$$
  $$\int_0^\infty\cos(a\tau)\cosh(b\tau)K_{i\tau}(x)\,d\tau=\frac\pi2
  e^{-x\cos b\cosh a}\cos(x\sin b\sinh a).$$
  As $b\to\pi/2$ these become the Fourier inversions of the representations
  in item 11.1, for instance
  $\sin(x\sinh a)=\frac2\pi\int_0^\infty\sinh(\frac{\pi\tau}2)K_{i\tau}(x)
  \sin(a\tau)\,d\tau$ as an improper integral.

* **11.11. Transform of the modified Bessel operator.** Let
  $f\in C^2(0,\infty)$, let $Af=x^2f''+xf'-x^2f$, and suppose that
  $\mathcal K[x^{-1}f]$ and $\mathcal K[x^{-1}Af]$ exist. If
  $x\bigl[f'(x)K_{i\tau}(x)-f(x)K_{i\tau}'(x)\bigr]\to0$ as $x\to0+$ and as
  $x\to\infty$, then
  $$\mathcal K[x^{-1}Af](\tau)=-\tau^2\,\mathcal K[x^{-1}f](\tau).$$

* **11.12. The Lebedev–Skalskaya transforms.** For real $a$, $x>0$ and real
  $\tau$,
  $$\mathrm{Re}\,K_{a+i\tau}(x)=\int_0^\infty e^{-x\cosh v}\cosh(av)\cos(\tau v)
  \,dv,\qquad
  \mathrm{Im}\,K_{a+i\tau}(x)=\int_0^\infty e^{-x\cosh v}\sinh(av)\sin(\tau v)
  \,dv,$$
  so $|\mathrm{Re}\,K_{a+i\tau}(x)|$ and $|\mathrm{Im}\,K_{a+i\tau}(x)|$ are at
  most $K_a(x)$. The Lebedev–Skalskaya transforms are
  $$\mathcal K^{\mathrm{Re}}f(\tau)=\int_0^\infty\mathrm{Re}\,K_{1/2+i\tau}(x)
  f(x)\,dx,\qquad
  \mathcal K^{\mathrm{Im}}f(\tau)=\int_0^\infty\mathrm{Im}\,K_{1/2+i\tau}(x)
  f(x)\,dx.$$
  They converge absolutely for $f\in L_{\nu,p}$, $1\le p<\infty$,
  $-1<\nu<\frac12$, and have the reciprocal formulas
  $$f(x)=\frac4{\pi^2}\int_0^\infty\cosh(\pi\tau)\,\mathrm{Re}\,K_{1/2+i\tau}(x)
  \,\mathcal K^{\mathrm{Re}}f(\tau)\,d\tau,\qquad
  f(x)=\frac4{\pi^2}\int_0^\infty\cosh(\pi\tau)\,\mathrm{Im}\,K_{1/2+i\tau}(x)
  \,\mathcal K^{\mathrm{Im}}f(\tau)\,d\tau,$$
  where the outer integrals are limits of regularized integrals. The map
  $f\mapsto\mathcal K^{\mathrm{Re}}f$, defined on $L^2(0,\infty)$ as a limit in
  mean, is an isometry of $L^2(0,\infty)$ onto
  $L^2\bigl((0,\infty),\frac4{\pi^2}\cosh(\pi\tau)\,d\tau\bigr)$.

## 12. The Mehler–Fock and other index transforms

The Mehler–Fock transform integrates against the conical function
$P_{-1/2+i\tau}(x)$, $x>1$, the Legendre function of complex degree
$-\frac12+i\tau$. It plays for the Legendre operator
$\frac d{dx}(x^2-1)\frac d{dx}$ on $(1,\infty)$ the role that the Hankel
transform plays for the Bessel operator. Throughout this section
$$\mathcal P f(\tau)=\int_1^\infty f(x)\,P_{-1/2+i\tau}(x)\,dx,\qquad\tau\ge0.$$
Sneddon writes $x=\cosh\alpha$ and transforms
$\int_0^\infty f(\alpha)P_{-1/2+i\tau}(\cosh\alpha)\sinh\alpha\,d\alpha$.
Yakubovich uses $x=2y^2+1$ and the index $\tau/2$. The section also treats
the transform of order $m$ with $P^{-m}_{-1/2+i\tau}$, and the index
transforms of Olevskii (Gauss function kernel) and Wimp (Whittaker function
kernel). Applications to boundary value problems are excluded.

* **12.1. Conical functions.** For $\alpha\ge0$ and real $\tau$,
  $P_{-1/2+i\tau}(\cosh\alpha)$ is real and even in $\tau$, and
  $$P_{-1/2+i\tau}(\cosh\alpha)=\frac{\sqrt2}\pi\int_0^\alpha
  \frac{\cos(\tau t)\,dt}{\sqrt{\cosh\alpha-\cosh t}}
  =\frac{\sqrt2}\pi\coth(\pi\tau)\int_\alpha^\infty
  \frac{\sin(\tau t)\,dt}{\sqrt{\cosh t-\cosh\alpha}},$$
  the second for $\tau\ne0$. Hence
  $|P_{-1/2+i\tau}(x)|\le P_{-1/2}(x)$ for $x\ge1$, and by Fourier cosine
  inversion
  $\int_0^\infty P_{-1/2+i\tau}(\cosh\alpha)\cos(\tau t)\,d\tau=
  \mathbf 1_{(0,\alpha)}(t)\,\bigl[2(\cosh\alpha-\cosh t)\bigr]^{-1/2}$ for
  $t\ne\alpha$. For $m=0,1,2,\ldots$,
  $$P^{-m}_{-1/2+i\tau}(\cosh\alpha)=\sqrt{\frac2\pi}\,
  \frac{(\sinh\alpha)^{-m}}{\Gamma(m+\frac12)}\int_0^\alpha\cos(\tau t)\,
  (\cosh\alpha-\cosh t)^{m-1/2}\,dt.$$

* **12.2. Mehler–Fock inversion theorem.** Let $f$ be piecewise continuous
  on $(1,\infty)$ and of bounded variation on every compact subinterval, and
  suppose that for every $a>1$
  $$\int_1^a|f(x)|(x-1)^{-3/4}\,dx<\infty,\qquad
  \int_a^\infty|f(x)|\,x^{-1/2}\log x\,dx<\infty.$$
  Then at every $x>1$
  $$\int_0^\infty\tau\tanh(\pi\tau)\,P_{-1/2+i\tau}(x)\,\mathcal Pf(\tau)\,d\tau
  =\tfrac12\bigl[f(x+)+f(x-)\bigr].$$
  Another sufficient condition is $\int_1^\infty|f(x)|(x+1)^{-1/2}dx<\infty$
  together with bounded variation of $f$ near $x$. In the variable
  $x=\cosh\alpha$ the pair reads
  $F(\tau)=\int_0^\infty f(\cosh\alpha)P_{-1/2+i\tau}(\cosh\alpha)\sinh\alpha
  \,d\alpha$ and
  $f(\cosh\alpha)=\int_0^\infty\tau\tanh(\pi\tau)F(\tau)P_{-1/2+i\tau}(\cosh\alpha)
  \,d\tau$.

* **12.3. Parseval relation and Plancherel theorem.** For suitable $f,g$
  on $(1,\infty)$,
  $$\int_1^\infty f(x)\,g(x)\,dx=\int_0^\infty\tau\tanh(\pi\tau)\,
  \mathcal Pf(\tau)\,\mathcal Pg(\tau)\,d\tau.$$
  It holds as an identity of absolutely convergent integrals when
  $g\in L^1((1,\infty),P_{-1/2}(x)\,dx)$ and
  $\mathcal Pf\in L^1((0,\infty),\tau e^{(\pi-\delta)\tau}d\tau)$ for some
  $\delta\in[0,\pi)$. The transform, defined on $L^2(1,\infty)$ as the limit
  in mean of $\int_1^Nf(x)P_{-1/2+i\tau}(x)\,dx$, is an isometry of
  $L^2(1,\infty)$ onto $L^2\bigl((0,\infty),\tau\tanh(\pi\tau)\,d\tau\bigr)$,
  and its inverse is the limit in mean of
  $\int_0^N\tau\tanh(\pi\tau)P_{-1/2+i\tau}(x)\,\mathcal Pf(\tau)\,d\tau$.

* **12.4. Factorization through the Fourier cosine transform.** Let
  $(Af)(y)=\int_y^\infty f(x)(x-y)^{-1/2}\,dx$ for $y\ge1$, and suppose the
  double integral below converges absolutely. Then
  $$\mathcal Pf(\tau)=\frac{\sqrt2}\pi\int_0^\infty\cos(\tau t)\,
  (Af)(\cosh t)\,dt.$$
  Thus $\mathcal P$ is a Fourier cosine transform composed with a
  Weyl fractional integral of order $\frac12$ in the variable $\cosh t$, and
  its inverse composes Fourier cosine inversion with the corresponding
  Abel-type inversion.

* **12.5. Composition with the Kontorovich–Lebedev and Hankel transforms.**
  For $x\ge0$ and real $\tau$,
  $$P_{-1/2+i\tau/2}(2x^2+1)=\frac{2\cosh(\pi\tau/2)}\pi\int_0^\infty
  J_0(xy)\,K_{i\tau}(y)\,dy.$$
  More generally, for $\mathrm{Re}\,(\alpha+\mu)>0$,
  $$\int_0^\infty y^{\alpha-1}J_\mu(xy)K_{i\tau}(y)\,dy=2^{\alpha-2}x^\mu
  \frac{\Gamma(\frac{\alpha+\mu+i\tau}2)\Gamma(\frac{\alpha+\mu-i\tau}2)}
  {\Gamma(\mu+1)}\,{}_2F_1\Bigl(\frac{\alpha+\mu+i\tau}2,
  \frac{\alpha+\mu-i\tau}2;\mu+1;-x^2\Bigr).$$
  Accordingly, put $\psi(y)=f(2y^2+1)$. Whenever the double integral
  converges absolutely,
  $$\mathcal Pf(\tau/2)=\frac{8\cosh(\pi\tau/2)}\pi\,
  \mathcal K\bigl[\mathcal H_0\psi\bigr](\tau),$$
  so the Mehler–Fock transform is a Kontorovich–Lebedev transform composed
  with a Hankel transform of order zero, and it can be inverted by inverting
  these two transforms in turn.

* **12.6. Transform pairs.** For $\mathrm{Re}\,a>0$,
  $$\int_1^\infty e^{-ax}P_{-1/2+i\tau}(x)\,dx=\sqrt{\frac2{\pi a}}\,K_{i\tau}(a).$$
  For $-1<t<1$,
  $\int_1^\infty(x+t)^{-1}P_{-1/2+i\tau}(x)\,dx=\pi\,\mathrm{sech}(\pi\tau)\,
  \mathsf P_{-1/2+i\tau}(t)$ with the Ferrers function. For $-\pi<\beta<\pi$ and
  $x>1$, with an absolutely convergent integral,
  $$\frac1{\sqrt{x+\cos\beta}}=\sqrt2\int_0^\infty\frac{\cosh(\beta\tau)}{\cosh(\pi\tau)}
  \,P_{-1/2+i\tau}(x)\,d\tau,$$
  so $(x+\cos\beta)^{-1/2}$ is the inverse transform, in the sense of item 12.2, of
  $\sqrt2\cosh(\beta\tau)/(\tau\sinh(\pi\tau))$. The forward integral
  $\int_1^\infty P_{-1/2+i\tau}(x)(x+\cos\beta)^{-1/2}dx$ diverges, even as an
  improper integral, because its integrand behaves like $x^{-1}\cos(\tau\log x+c)$;
  it equals that value only as the limit $\varepsilon\to0+$ of the integrals with
  $(x+\cos\beta)^{-1/2-\varepsilon}$. The same holds for Sneddon's pair
  $\mathrm{sech}(\alpha/2)\leftrightarrow2/(\tau\sinh\pi\tau)$, the case $\beta=0$. For $t>0$,
  $\int_1^{\cosh t}(\cosh t-x)^{-1/2}P_{-1/2+i\tau}(x)\,dx=\sqrt2\,\tau^{-1}\sin(t\tau)$.

* **12.7. Index integrals from the inversion and Parseval theorems.** For
  $x>1$ and $-1<t<1$,
  $$\pi\int_0^\infty\frac{\tau\sinh(\pi\tau)}{\cosh^2(\pi\tau)}\,
  P_{-1/2+i\tau}(x)\,\mathsf P_{-1/2+i\tau}(t)\,d\tau=\frac1{x+t}.$$
  For $-1<s,t<1$ with $s\ne t$,
  $$\int_0^\infty\frac{\tau\sinh(\pi\tau)}{\cosh^3(\pi\tau)}\,
  \mathsf P_{-1/2+i\tau}(s)\,\mathsf P_{-1/2+i\tau}(t)\,d\tau=
  \frac1{\pi^2(t-s)}\log\frac{1+t}{1+s},$$
  and the value at $s=t$ is $1/(\pi^2(1+s))$.

* **12.8. Mehler–Fock transform of order $m$.** Let $m=0,1,2,\ldots$ and
  $\mathcal P_mf(\tau)=\int_1^\infty f(x)\,P^{-m}_{-1/2+i\tau}(x)\,dx$, with the
  Legendre functions $P^{\pm m}_\nu$ on $(1,\infty)$ (no Condon–Shortley
  phase). Since $P^{-m}_\nu=\frac{\Gamma(\nu-m+1)}{\Gamma(\nu+m+1)}P^m_\nu$,
  $$P^{m}_{-1/2+i\tau}(x)=(-1)^m\,w_m(\tau)\,P^{-m}_{-1/2+i\tau}(x),\qquad
  w_m(\tau)=\prod_{k=1}^m\bigl(\tau^2+(k-\tfrac12)^2\bigr).$$
  Formally (the admissible class of $f$ has not been determined), the
  inversion and Parseval formulas are
  $$f(x)=(-1)^m\int_0^\infty\tau\tanh(\pi\tau)\,P^{m}_{-1/2+i\tau}(x)\,
  \mathcal P_mf(\tau)\,d\tau=\int_0^\infty\tau\tanh(\pi\tau)\,w_m(\tau)\,
  P^{-m}_{-1/2+i\tau}(x)\,\mathcal P_mf(\tau)\,d\tau,$$
  $$\int_1^\infty f(x)g(x)\,dx=\int_0^\infty\tau\tanh(\pi\tau)\,w_m(\tau)\,
  \mathcal P_mf(\tau)\,\mathcal P_mg(\tau)\,d\tau.$$
  The kernel has the Mehler–Dirichlet form of item 12.1. For complex order
  $\kappa$ the generalized Mehler–Fock transform uses the kernel
  $P^\kappa_{-1/2+i\tau}$ and the weight
  $\pi^{-1}\tau\sinh(\pi\tau)\Gamma(\frac12-\kappa+i\tau)\Gamma(\frac12-\kappa-i\tau)$,
  which equals $\tau\tanh(\pi\tau)w_m(\tau)$ for $\kappa=-m$.

* **12.9. Olevskii transform (index hypergeometric transform).** Let
  $a>0$. The transform
  $$g(\tau)=\lim_{M,N\to\infty}\int_{1/M}^N{}_2F_1(a+i\tau,a-i\tau;2a;-y)\,
  f(y)\,dy,$$
  the limit taken in mean, is an isomorphism of $L^2((0,\infty),y^{1-2a}dy)$
  onto $L^2\bigl((0,\infty),\tau\sinh(2\pi\tau)|\Gamma(a+i\tau)|^4d\tau\bigr)$. Its
  inverse is
  $$f(x)=\frac{x^{2a-1}}{\pi^2\Gamma(2a)^2}\int_0^\infty{}_2F_1(a+i\tau,a-i\tau;
  2a;-x)\,\tau\sinh(2\pi\tau)\,|\Gamma(a+i\tau)|^4\,g(\tau)\,d\tau$$
  (a limit in mean), and the Parseval identity is
  $$\int_0^\infty y^{1-2a}|f(y)|^2\,dy=\frac1{\pi^2\Gamma(2a)^2}\int_0^\infty
  \tau\sinh(2\pi\tau)\,|\Gamma(a+i\tau)^2g(\tau)|^2\,d\tau.$$
  With $y=\sinh^2t$ the kernel is the Jacobi function
  $\phi^{(2a-1,0)}_{2\tau}(t)$. For $a=\frac12$ the kernel is
  $P_{-1/2+i\tau}(1+2y)$, and the theorem becomes the Plancherel theorem of
  item 12.3 under $x=1+2y$.

* **12.10. Olevskii transforms as compositions.** Let
  $\mathrm{Re}\,(\alpha+\mu)>0$ and $\mu>-\frac12$, and let
  $k_\tau(x)=\int_0^\infty y^{\alpha-1}J_\mu(xy)K_{i\tau}(y)\,dy$ be the Gauss
  function kernel of item 12.5. For $f$ such that the double integral
  converges absolutely, the index transform
  $\mathcal O f(\tau)=\int_0^\infty f(x)\,k_\tau(x)\,dx$ factorizes as
  $$\mathcal Of=\mathcal K\bigl[y^{\alpha-1}\,\mathcal H_\mu[x^{-1}f](y)\bigr],$$
  and it is inverted by inverting $\mathcal K$ (item 11.4) and then
  $\mathcal H_\mu$ (item 10.2). Carried out in weighted spaces $L_{\nu,p}$
  with $1<p\le2$, this gives an explicit inversion formula with weight
  $\tau\sinh((\pi-\varepsilon)\tau)$, $\varepsilon\to0+$, and a kernel of the
  same ${}_2F_1$ type. The case $\mu=0$, $\alpha=1$
  gives the Mehler–Fock transform, by item 12.5.

* **12.11. Wimp's index transform with Whittaker functions.** Formally, for
  $x>0$,
  $$f(x)=\frac{x^\alpha e^{1/(2x)}}{\pi^2}\int_0^\infty\tau\sinh(2\pi\tau)\,
  \Gamma(\tfrac12-\mu-i\tau)\Gamma(\tfrac12-\mu+i\tau)\,W_{\mu,i\tau}(1/x)
  \int_0^\infty W_{\mu,i\tau}(1/t)\,t^{-\alpha}e^{-1/(2t)}f(t)\,dt\,d\tau,$$
  where $W_{\mu,i\tau}$ is the Whittaker function. The expansion holds in the
  Mellin-type function spaces and under the parameter restrictions of
  Yakubovich–Luchko. The Mehler–Fock, generalized Mehler–Fock and Olevskii
  transforms belong to the same family of index transforms.

## 13. Abel integral equations and fractional integrals

Fractional integrals of Riemann–Liouville and Weyl type, the Abel integral
equation they define, and the Erdélyi–Kober variants that arise from radial
symmetry. The Abel transform of a radial function is the Radon transform
(section 14) of the corresponding radial function in the plane. Throughout,
$\mathrm{Re}\,\alpha>0$ unless stated otherwise. The Laplace and Mellin
transforms are those of the preamble.

* **13.1. Riemann–Liouville fractional integrals.** Let $-\infty<a<b<\infty$
  and $f\in L^1(a,b)$. The left- and right-sided fractional integrals of order
  $\alpha$ are
  $$I^\alpha_{a+}f(x)=\frac1{\Gamma(\alpha)}\int_a^x\frac{f(y)\,dy}{(x-y)^{1-\alpha}},
  \qquad
  I^\alpha_{b-}f(x)=\frac1{\Gamma(\alpha)}\int_x^b\frac{f(y)\,dy}{(y-x)^{1-\alpha}},$$
  for $a<x<b$. They are bounded on $L^p(a,b)$ for $1\le p\le\infty$, and
  $I^\alpha_{a+}=AI^\alpha_{b-}A$ with $Af(x)=f(a+b-x)$. For a positive integer
  $n$, $I^n_{a+}f$ is the $n$-fold iterated integral of $f$ from $a$. For
  $\mathrm{Re}\,\beta>0$,
  $$I^\alpha_{a+}\bigl[(y-a)^{\beta-1}\bigr](x)
  =\frac{\Gamma(\beta)}{\Gamma(\alpha+\beta)}(x-a)^{\alpha+\beta-1}.$$
  On the half-line, $I^\alpha_+f=I^\alpha_{0+}f$ is defined almost everywhere for
  every $f$ integrable on $(0,X)$ for each $X>0$, that is, locally integrable on
  $[0,\infty)$.

* **13.2. Semigroup property and fractional derivatives.** If $f\in L^1(a,b)$
  and $\mathrm{Re}\,\alpha,\mathrm{Re}\,\beta>0$, then
  $I^\alpha_{a+}I^\beta_{a+}f=I^{\alpha+\beta}_{a+}f$, and likewise for
  $I_{b-}$. For $\mathrm{Re}\,\alpha>0$ write $\alpha=m+\alpha_0$ with
  $m=\lfloor\mathrm{Re}\,\alpha\rfloor$ and $0\le\mathrm{Re}\,\alpha_0<1$, and
  define the Riemann–Liouville derivative
  $D^\alpha_{a+}\varphi=(d/dx)^{m+1}I^{1-\alpha_0}_{a+}\varphi$. Then
  $D^\alpha_{a+}I^\alpha_{a+}f=f$ almost everywhere for every
  $f\in L^1(a,b)$, so $D^\alpha_{a+}$ is a left inverse of $I^\alpha_{a+}$.
  For $\mathrm{Re}\,\beta>-1$,
  $$D^\alpha_{a+}\bigl[(y-a)^\beta\bigr](x)
  =\frac{\Gamma(\beta+1)}{\Gamma(\beta+1-\alpha)}(x-a)^{\beta-\alpha},$$
  which vanishes when $\alpha=\beta+k+1$ for some $k=0,1,2,\ldots$.

* **13.3. Laplace transform of a fractional integral.** Let $f$ be locally
  integrable on $[0,\infty)$ with $\int_0^\infty|f(t)|e^{-\sigma t}\,dt<\infty$
  for some $\sigma\ge0$. For $\mathrm{Re}\,s>\sigma$,
  $$\mathcal L\bigl[I^\alpha_+f\bigr](s)=s^{-\alpha}\,\mathcal Lf(s),$$
  with the principal branch of $s^{-\alpha}$. This is the convolution theorem
  applied to $I^\alpha_+f=f*\bigl(t^{\alpha-1}/\Gamma(\alpha)\bigr)$ on
  $(0,\infty)$. For example
  $I^\alpha_+[t^\beta]=\Gamma(\beta+1)\,t^{\alpha+\beta}/\Gamma(\alpha+\beta+1)$
  for $\beta>-1$.

* **13.4. Weyl fractional integral.** For $f$ on $(0,\infty)$ the right-sided
  (Liouville–Weyl) integral is
  $$I^\alpha_-f(x)=\frac1{\Gamma(\alpha)}\int_x^\infty\frac{f(y)\,dy}{(y-x)^{1-\alpha}}
  =\frac1{\Gamma(\alpha)}\int_0^\infty t^{\alpha-1}f(x+t)\,dt .$$
  Let $\alpha>0$ and $a>0$. If $\int_a^\infty|f(y)|\,y^{\alpha-1}\,dy<\infty$, then
  $I^\alpha_-f(x)$ is finite for almost every $x>a$. If $f\ge0$ is locally
  integrable on $[a,\infty)$ and this integral diverges, then
  $I^\alpha_-f(x)=\infty$ for every $x\ge a$. Provided the integrals exist in
  the Lebesgue sense, $I^\alpha_-I^\beta_-f=I^{\alpha+\beta}_-f$,
  $I^\alpha_-f(x)=x^{\alpha-1}I^\alpha_+f_1(1/x)$ with
  $f_1(x)=x^{-\alpha-1}f(1/x)$, and
  $$\int_0^\infty f(x)\,I^\alpha_+\varphi(x)\,dx
  =\int_0^\infty\varphi(x)\,I^\alpha_-f(x)\,dx .$$
  Moreover $I^\alpha_-[e^{-ay}](x)=a^{-\alpha}e^{-ax}$ for $\mathrm{Re}\,a>0$,
  and $I^\alpha_-[y^{-\mu}](x)=\Gamma(\mu-\alpha)\,x^{\alpha-\mu}/\Gamma(\mu)$
  for $0<\mathrm{Re}\,\alpha<\mathrm{Re}\,\mu$.

* **13.5. Mellin transforms of fractional integrals.** Let $s=\sigma+i\tau$. If
  $\int_0^\infty|f(t)|\,t^{\sigma+\mathrm{Re}\,\alpha-1}\,dt<\infty$, then
  $$\mathcal M\bigl[I^\alpha_+f\bigr](s)
  =\frac{\Gamma(1-\alpha-s)}{\Gamma(1-s)}\,\mathcal Mf(s+\alpha)
  \quad(\sigma+\mathrm{Re}\,\alpha<1),$$
  $$\mathcal M\bigl[I^\alpha_-f\bigr](s)
  =\frac{\Gamma(s)}{\Gamma(s+\alpha)}\,\mathcal Mf(s+\alpha)
  \quad(\sigma>0).$$

* **13.6. Abel integral equation: uniqueness and inversion.** Let
  $0<\alpha<1$ and consider
  $$I^\alpha_{a+}f(x)=\frac1{\Gamma(\alpha)}\int_a^x\frac{f(y)\,dy}{(x-y)^{1-\alpha}}
  =\varphi(x),\qquad a<x<b .$$
  If $f\in L^1(a,b)$ solves it, then $f=D^\alpha_{a+}\varphi$; in particular
  the solution in $L^1(a,b)$ is unique. If $\varphi$ is absolutely continuous
  on $[a,b]$, the equation has the unique solution $f\in L^1(a,b)$
  $$f(x)=\frac1{\Gamma(1-\alpha)}\Bigl[\frac{\varphi(a)}{(x-a)^\alpha}
  +\int_a^x\frac{\varphi'(y)\,dy}{(x-y)^\alpha}\Bigr].$$
  If $\varphi\in C^1[a,b]$, then $D^\alpha_{a+}\varphi$ also has the Marchaud form
  $$D^\alpha_{a+}\varphi(x)=\frac{\varphi(x)}{\Gamma(1-\alpha)(x-a)^\alpha}
  +\frac{\alpha}{\Gamma(1-\alpha)}\int_a^x\frac{\varphi(x)-\varphi(y)}{(x-y)^{1+\alpha}}\,dy .$$
  The case $\alpha\ge1$ reduces to $0<\alpha<1$ by differentiation.

* **13.7. Solvability of the Abel equation.** Let $0<\alpha<1$ and
  $\varphi\in L^1(a,b)$. The existence of $D^\alpha_{a+}\varphi$ in $L^1(a,b)$
  does not by itself make it a solution. If $I^{1-\alpha}_{a+}\varphi$ is
  absolutely continuous on $[a,b]$, then
  $$I^\alpha_{a+}D^\alpha_{a+}\varphi(x)
  =\varphi(x)-\bigl(I^{1-\alpha}_{a+}\varphi\bigr)(a)\,
  \frac{(x-a)^{\alpha-1}}{\Gamma(\alpha)} .$$
  Consequently the Abel equation 13.6 has a solution in $L^1(a,b)$ if and only
  if $I^{1-\alpha}_{a+}\varphi$ is absolutely continuous on $[a,b]$ and
  $(I^{1-\alpha}_{a+}\varphi)(a)=0$.

* **13.8. Classical form of Abel's equation.** Let $0<\alpha<1$. The equation
  $$\int_0^x\frac{\phi(t)\,dt}{(x-t)^\alpha}=g(x),\qquad x>0,$$
  is $\Gamma(1-\alpha)\,I^{1-\alpha}_{0+}\phi=g$. Its solution is
  $$\phi(x)=\frac{\sin\pi\alpha}{\pi}\,\frac{d}{dx}\int_0^x\frac{g(t)\,dt}{(x-t)^{1-\alpha}},$$
  and, when $g$ is absolutely continuous on each $[0,X]$,
  $$\phi(x)=\frac{\sin\pi\alpha}{\pi}\Bigl[\frac{g(0)}{x^{1-\alpha}}
  +\int_0^x\frac{g'(t)\,dt}{(x-t)^{1-\alpha}}\Bigr].$$
  Here $g(0)$ means the limit $g(0+)$ of the left-hand side, which need not
  vanish. The equation $\int_a^x\phi(t)(x-t)^{-\alpha}dt=g(x)$ on $x>a$ is
  solved by the same formulas with $0$ replaced by $a$.

* **13.9. Erdélyi–Kober operators.** For $\mathrm{Re}\,\alpha>0$ and
  $\eta\ge-\tfrac12$, and $f$ on $(0,\infty)$,
  $$I^\alpha_\eta f(t)=\frac{2t^{-2\alpha-2\eta}}{\Gamma(\alpha)}
  \int_0^t(t^2-r^2)^{\alpha-1}r^{2\eta+1}f(r)\,dr,\qquad
  K^\alpha_\eta f(t)=\frac{2t^{2\eta}}{\Gamma(\alpha)}
  \int_t^\infty(r^2-t^2)^{\alpha-1}r^{-2\alpha-2\eta+1}f(r)\,dr .$$
  For $f$ smooth and supported in a compact subset of $(0,\infty)$,
  $I^\alpha_\eta f$ extends to an entire function of $\alpha$ with
  $I^0_\eta f=f$, and
  $$I^\beta_{\eta+\alpha}I^\alpha_\eta f=I^{\alpha+\beta}_\eta f,\qquad
  (I^\alpha_\eta)^{-1}=I^{-\alpha}_{\eta+\alpha}.$$
  The modified operators
  $$I^\alpha_{\pm,2}f(t)=\frac2{\Gamma(\alpha)}\int(\pm(t^2-r^2))^{\alpha-1}f(r)\,r\,dr,$$
  over $0<r<t$ for $+$ and $r>t$ for $-$, satisfy
  $I^\alpha_{\pm,2}=A^{-1}I^\alpha_\pm A$ with $Af(t)=f(\sqrt t)$, and
  $I^\alpha_{\pm,2}I^\beta_{\pm,2}f=I^{\alpha+\beta}_{\pm,2}f$ whenever the
  right-hand side exists in the Lebesgue sense.

* **13.10. Abel transform of a radial function.** For $f$ on $(0,\infty)$ with
  $\int_a^\infty|f(r)|\,dr<\infty$ for every $a>0$, the Abel transform
  $$\mathcal Af(x)=2\int_x^\infty\frac{f(r)\,r\,dr}{\sqrt{r^2-x^2}}
  =\sqrt\pi\,I^{1/2}_{-,2}f(x)$$
  is finite for almost every $x>0$. If $\int_0^\infty|f(r)|\,r\,dr<\infty$,
  then for almost every $r>0$
  $$f(r)=-\frac1{\pi r}\,\frac{d}{dr}\int_r^\infty
  \frac{\mathcal Af(x)\,x\,dx}{\sqrt{x^2-r^2}} .$$
  If moreover $\mathcal Af$ is locally absolutely continuous on $(0,\infty)$,
  tends to $0$ at infinity, and $(\mathcal Af)'(x)(x^2-r^2)^{-1/2}$ is
  integrable on $(r,\infty)$, then
  $f(r)=-\pi^{-1}\int_r^\infty(\mathcal Af)'(x)(x^2-r^2)^{-1/2}dx$.
  Examples: $\mathcal A[e^{-\pi r^2}](x)=e^{-\pi x^2}$;
  $\mathcal A[\mathbf 1_{[0,a)}](x)=2\sqrt{a^2-x^2}$ for $0<x<a$ and $0$ for
  $x\ge a$; $\mathcal A[(a^2+r^2)^{-1}](x)=\pi(a^2+x^2)^{-1/2}$ for $a>0$.

* **13.11. Abel transform as a Radon transform.** Let $n\ge2$ and let
  $f(x)=f_0(|x|)$ be radial on $\mathbb R^n$ with
  $\int_{|x|>a}|f(x)|\,|x|^{-1}dx<\infty$ for every $a>0$. Then the Radon
  transform 14.1 is independent of $\theta$ and equals
  $$Rf(\theta,p)=F_0(p)=|S^{n-2}|\int_{|p|}^\infty f_0(r)\,(r^2-p^2)^{(n-3)/2}\,r\,dr
  =\pi^{(n-1)/2}\,I^{(n-1)/2}_{-,2}f_0(|p|),$$
  with $|S^{n-2}|=2\pi^{(n-1)/2}/\Gamma(\frac{n-1}2)$. For $f\ge0$ and
  divergent integral, $Rf\equiv\infty$. In the plane, $Rf(\theta,p)=\mathcal
  Af_0(|p|)$. With $D=(2r)^{-1}d/dr$: if $n$ is odd,
  $f_0(r)=\pi^{(1-n)/2}(-D)^{(n-1)/2}F_0(r)$; if $n$ is even and
  $f\in L^1(\mathbb R^n)$,
  $$f_0(r)=2\pi^{-n/2}(-D)^{n/2}\int_r^\infty F_0(s)\,(s^2-r^2)^{-1/2}\,s\,ds .$$

* **13.12. Abel, Fourier and Hankel transforms.** Let $f$ be as in 13.10 with
  $\int_0^\infty|f(r)|\,r\,dr<\infty$. Then the one-dimensional Fourier
  transform of the even extension of $\mathcal Af$ is the zero-order Hankel
  transform of $f$:
  $$\int_{-\infty}^\infty\mathcal Af(|p|)\,e^{-2\pi ipq}\,dp
  =2\pi\int_0^\infty f(r)\,J_0(2\pi qr)\,r\,dr,\qquad q\in\mathbb R .$$
  This is the projection-slice theorem 14.2 for radial functions in the plane.

## 14. The Radon transform

The Radon transform integrates a function over hyperplanes. Throughout,
$n\ge2$, $S^{n-1}$ is the unit sphere with surface measure $d\theta$ and
$|S^{n-1}|=2\pi^{n/2}/\Gamma(n/2)$, and the hyperplane
$\{x:x\cdot\theta=p\}$ is parametrized by
$(\theta,p)\in S^{n-1}\times\mathbb R$, with $(\theta,p)$ and $(-\theta,-p)$
giving the same hyperplane. Functions on $S^{n-1}\times\mathbb R$ are
transformed in $p$: $\hat g(\theta,\sigma)=\int g(\theta,p)e^{-2\pi ip\sigma}dp$.
For real $\beta$, $\Lambda^\beta$ acts in $p$ by the multiplier $|\sigma|^\beta$,
and the Riesz operator $I^\gamma$ on $\mathbb R^n$ acts by the multiplier
$|\xi|^{-\gamma}$ for $\gamma<n$. Thus $-\Delta$ has symbol $4\pi^2|\xi|^2$.
$H$ is the Hilbert transform of the preamble acting in $p$.

* **14.1. Definition and elementary properties.** For $f\in L^1(\mathbb R^n)$,
  $$Rf(\theta,p)=\int_{x\cdot\theta=p}f(x)\,dm(x)
  =\int_{\theta^\perp}f(p\theta+y)\,dy,$$
  $dm$ the Euclidean measure on the hyperplane. For each $\theta$ this exists
  for almost every $p$, $\int_{\mathbb R}|Rf(\theta,p)|\,dp\le\|f\|_1$, and
  $\int_{\mathbb R}Rf(\theta,p)\,dp=\int_{\mathbb R^n}f$. Further:
  - $Rf(-\theta,-p)=Rf(\theta,p)$;
  - for $t\in\mathbb R^n$ and $f_t(x)=f(x+t)$, $Rf_t(\theta,p)=Rf(\theta,p+t\cdot\theta)$;
  - $R(\partial_if)=\theta_i\,\partial_pRf$ and $R(\Delta f)=\partial_p^2Rf$ for
    $f\in\mathcal S(\mathbb R^n)$;
  - for $g$ on $\mathbb R$, $\int Rf(\theta,p)g(p)\,dp=\int f(x)g(x\cdot\theta)\,dx$
    whenever either side converges absolutely with $|f|,|g|$;
  - $\int Rf(\theta,p)\,p^k\,dp=\int f(x)(x\cdot\theta)^k\,dx$ is a homogeneous
    polynomial of degree $k$ in $\theta$ when $|x|^kf\in L^1$.

* **14.2. Projection-slice theorem.** For $f\in L^1(\mathbb R^n)$, every
  $\theta\in S^{n-1}$ and $\sigma\in\mathbb R$,
  $$\widehat{Rf}(\theta,\sigma)=\hat f(\sigma\theta).$$
  If also $\sigma\mapsto\hat f(\sigma\theta)$ is integrable on $\mathbb R$, which for
  $\hat f\in L^1(\mathbb R^n)$ holds for almost every $\theta$, then
  $Rf(\theta,p)=\int_{\mathbb R}\hat f(\sigma\theta)e^{2\pi ip\sigma}d\sigma$ for almost every $p$.
  For $f,g\in L^1(\mathbb R^n)$, $R(f*g)(\theta,\cdot)=Rf(\theta,\cdot)*Rg(\theta,\cdot)$
  in the $p$ variable. Hence $R$ is injective on $L^1(\mathbb R^n)$.

* **14.3. Backprojection.** The dual transform is
  $R^\#g(x)=\int_{S^{n-1}}g(\theta,x\cdot\theta)\,d\theta$; it integrates $g$
  over the hyperplanes through $x$. For $f$ on $\mathbb R^n$ and $g$ on
  $S^{n-1}\times\mathbb R$,
  $$\int_{S^{n-1}}\int_{\mathbb R}Rf(\theta,p)\,g(\theta,p)\,dp\,d\theta
  =\int_{\mathbb R^n}f(x)\,R^\#g(x)\,dx$$
  whenever either side converges absolutely with $|f|,|g|$. For
  $f\in L^p(\mathbb R^n)$, $1\le p<n/(n-1)$,
  $$R^\#Rf=|S^{n-2}|\,|x|^{-1}*f=2\,I^{n-1}f .$$
  For $f\in\mathcal S(\mathbb R^n)$ and
  $g\in\mathcal S(S^{n-1}\times\mathbb R)$,
  $(R^\#g)*f=R^\#(g*Rf)$, the convolution on the right acting in $p$.

* **14.4. Inversion through Riesz potentials.** For $f\in\mathcal S(\mathbb R^n)$
  and $\gamma<n$,
  $$f=\tfrac12\,I^{-\gamma}R^\#\Lambda^{\,n-1-\gamma}Rf .$$
  With $\gamma=0$ this is $f=\frac12R^\#\Lambda^{n-1}Rf$ (filtered
  backprojection). With $\gamma=n-1$ it is
  $$f=\tfrac12(2\pi)^{1-n}(-\Delta)^{(n-1)/2}R^\#Rf .$$
  For $n$ even, $(-\Delta)^{(n-1)/2}$ is the Fourier multiplier
  $(2\pi|\xi|)^{n-1}$. The same formula holds for smooth $f$ with
  $f(x)=O(|x|^{-N})$ for some $N>n-1$.

* **14.5. Inversion in odd dimension.** Let $n$ be odd and
  $f\in\mathcal S(\mathbb R^n)$. Then
  $$f(x)=\tfrac12(2\pi)^{1-n}(-1)^{(n-1)/2}\int_{S^{n-1}}
  \partial_p^{\,n-1}Rf(\theta,x\cdot\theta)\,d\theta
  =\tfrac12(-4\pi^2)^{(1-n)/2}\,\Delta^{(n-1)/2}R^\#Rf(x).$$
  For $n=3$, $f=-(8\pi^2)^{-1}\Delta R^\#Rf$. The inversion is local: $f(x)$
  is determined by $Rf$ on the hyperplanes meeting any neighbourhood of $x$.

* **14.6. Inversion in even dimension.** Let $n$ be even and
  $f\in\mathcal S(\mathbb R^n)$. Then
  $$f(x)=\tfrac12(2\pi)^{1-n}(-1)^{(n-2)/2}\int_{S^{n-1}}
  \bigl(H\partial_p^{\,n-1}Rf\bigr)(\theta,x\cdot\theta)\,d\theta .$$
  For $n=2$,
  $$f(x)=\frac1{4\pi^2}\int_{S^1}\mathrm{p.v.}\!\int_{\mathbb R}
  \frac{\partial_pRf(\theta,q)}{x\cdot\theta-q}\,dq\,d\theta .$$
  Because $H$ is not local, $f(x)$ depends on $Rf$ on all hyperplanes
  meeting the support of $f$.

* **14.7. Plancherel formula.** For $f,g\in\mathcal S(\mathbb R^n)$,
  $$\int_{\mathbb R^n}f\bar g\,dx
  =\tfrac12\int_{S^{n-1}}\int_{\mathbb R}\Lambda^{n-1}Rf(\theta,p)\,
  \overline{Rg(\theta,p)}\,dp\,d\theta,\qquad
  \|f\|_2^2=\tfrac12\bigl\|\Lambda^{(n-1)/2}Rf\bigr\|^2_{L^2(S^{n-1}\times\mathbb R)} .$$
  The map $f\mapsto\Lambda^{(n-1)/2}Rf$ extends to an isometry of
  $L^2(\mathbb R^n)$ onto the even functions in
  $L^2(S^{n-1}\times\mathbb R,\tfrac12\,d\theta\,dp)$.

* **14.8. Range on $\mathcal S$ and on $C_c^\infty$ (Helgason–Ludwig).** Let
  $\mathcal S_H$ be the space of $g\in\mathcal S(S^{n-1}\times\mathbb R)$ with
  $g(-\theta,-p)=g(\theta,p)$ such that for each $k=0,1,2,\ldots$ the moment
  $\int g(\theta,p)\,p^k\,dp$ is the restriction to $S^{n-1}$ of a homogeneous
  polynomial of degree $k$. Then $R$ is a linear bijection of
  $\mathcal S(\mathbb R^n)$ onto $\mathcal S_H$, and a bijection of
  $C_c^\infty(\mathbb R^n)$ onto the compactly supported elements of
  $\mathcal S_H$. For $g\in\mathcal S_H$ and $A>0$, $g(\theta,p)=0$ for
  $|p|>A$ if and only if $R^{-1}g$ vanishes for $|x|>A$.

* **14.9. Support theorem.** Let $f\in C(\mathbb R^n)$ with $|x|^kf(x)$ bounded
  for every $k\ge0$, and let $A>0$. If $Rf(\theta,p)=0$ for all $|p|>A$, then
  $f(x)=0$ for $|x|>A$. More generally, if $Rf$ vanishes on every hyperplane
  disjoint from a compact convex set $C$, then $f=0$ outside $C$. The decay
  hypothesis cannot be dropped: in $\mathbb R^2=\mathbb C$, $(x+iy)^{-5}$,
  altered in a small disc about $0$ to be smooth, has zero integral over
  every line outside the unit circle.

* **14.10. Injectivity and its limits.** If $f\in C_c(\mathbb R^n)$ and
  $Rf(\theta,p)=0$ for all $p$ and all $\theta$ in a nonempty open subset of
  $S^{n-1}$, then $f\equiv0$. The Radon transform of a compactly supported
  distribution $S$, defined by duality with $R^\#$, is injective: with
  $\Lambda=\partial_p^{n-1}$ for $n$ odd and $\Lambda=H\partial_p^{n-1}$ for
  $n$ even, $S$ is recovered as $c\,R^\#\Lambda RS$ with a constant
  $c\ne0$. Without decay injectivity fails: there is an entire function
  $f\not\equiv0$ on $\mathbb C=\mathbb R^2$ such that every derivative
  $f^{(k)}$ is integrable on every line and has integral $0$ over every line.

* **14.11. Radon transforms of explicit functions.** For $\theta\in S^{n-1}$ and
  $p\in\mathbb R$:
  - $R[e^{-a|x|^2}](\theta,p)=(\pi/a)^{(n-1)/2}e^{-ap^2}$ for $a>0$; in
    particular $R[e^{-\pi|x|^2}]=e^{-\pi p^2}$;
  - for the ball $B_a=\{|x|<a\}$,
    $R\mathbf 1_{B_a}(\theta,p)=\dfrac{\pi^{(n-1)/2}}{\Gamma(\frac{n+1}2)}\,
    (a^2-p^2)_+^{(n-1)/2}$, the $(n-1)$-volume of the section;
  - for $\mathrm{Re}\,\lambda>0$,
    $R\bigl[(a^2-|x|^2)_+^{\lambda/2-1}\bigr]
    =c_\lambda\,(a^2-p^2)_+^{(\lambda+n-1)/2-1}$ and, for $u>0$,
    $R\bigl[(u+|x|^2)^{-(\lambda+n-1)/2}\bigr]=c_\lambda\,(u+p^2)^{-\lambda/2}$,
    where $c_\lambda=\pi^{(n-1)/2}\Gamma(\lambda/2)/\Gamma(\frac{\lambda+n-1}2)$;
  - for $n=2$, $\theta=(\cos\phi,\sin\phi)$, integers $l,k\ge0$ and $c>0$,
    $$R\bigl[H_l(cx_1)H_k(cx_2)e^{-c^2|x|^2}\bigr](\theta,p)
    =\frac{\sqrt\pi}{c}\cos^l\!\phi\,\sin^k\!\phi\;H_{l+k}(cp)\,e^{-c^2p^2},$$
    with $H_m$ the Hermite polynomials.

* **14.12. X-ray transform.** For $f\in L^1(\mathbb R^n)$, $\theta\in S^{n-1}$
  and $x\in\theta^\perp$, $Pf(\theta,x)=\int_{\mathbb R}f(x+t\theta)\,dt$. The
  Fourier transform on $\theta^\perp$ satisfies $\widehat{P_\theta f}(\eta)=\hat f(\eta)$
  for $\eta\in\theta^\perp$. With $P^\#g(x)=\int_{S^{n-1}}g(\theta,E_\theta x)\,d\theta$,
  $E_\theta$ the orthogonal projection onto $\theta^\perp$,
  $P^\#Pf=2\,|x|^{1-n}*f$ for $f\in\mathcal S(\mathbb R^n)$. For $n=2$ the
  X-ray and Radon transforms coincide up to labelling:
  $Pf(\theta,x)=Rf(\theta^\perp,x\cdot\theta^\perp)$, where $\theta^\perp$ is
  $\theta$ rotated by $\pi/2$.

* **14.13. Funk transform.** For $f\in L^1(S^{n-1})$, $n\ge3$,
  $\mathcal Ff(\theta)=\int_{S^{n-1}\cap\theta^\perp}f(\sigma)\,d_\theta\sigma$,
  with $d_\theta\sigma$ the rotation-invariant probability measure on the great
  subsphere. It is bounded on $L^p(S^{n-1})$, $1\le p\le\infty$, and on
  $C(S^{n-1})$, with norm $1$. For a spherical harmonic $Y_m$ of degree $m$,
  $\mathcal FY_m=f_mY_m$ with $f_m=0$ for $m$ odd and
  $$f_m=(-1)^{m/2}\frac{\Gamma(\frac{n-1}2)\,\Gamma(\frac{m+1}2)}
  {\sqrt\pi\,\Gamma(\frac{m+n-1}2)}\qquad(m\text{ even}).$$
  Hence $\mathcal F$ annihilates odd functions and is injective on even
  functions in $L^1(S^{n-1})$.

* **14.14. Singular value decomposition on the ball.** Let $\lambda>n/2-1$,
  $B$ the open unit ball, $W(x)=(1-|x|^2)^{n/2-\lambda}$ and
  $w(t)=(1-t^2)^{1/2-\lambda}$. Then $R$ is bounded from $L^2(B;W\,dx)$ to the
  even functions in $L^2(S^{n-1}\times(-1,1);w\,d\theta\,dt)$. Let
  $\{Y_{m,\mu}\}$ be a real orthonormal basis of spherical harmonics, and for
  $\nu=(m,\mu,k)$ with $m,k\ge0$ put
  $$\eta_\nu(x)=c_\nu|x|^m(1-|x|^2)^{\lambda-n/2}
  P_k^{(\lambda-n/2,\,m+n/2-1)}(2|x|^2-1)\,Y_{m,\mu}(x/|x|),\qquad
  \zeta_\nu(\theta,t)=d_\nu(1-t^2)^{\lambda-1/2}C^{\lambda}_{m+2k}(t)\,Y_{m,\mu}(\theta),$$
  with $P^{(a,b)}_k$ Jacobi and $C^\lambda_N$ Gegenbauer polynomials and
  $$c_\nu^2=\frac{2\,k!\,(2k+\lambda+m)\,\Gamma(k+m+\lambda)}
  {\Gamma(k+\lambda-\frac n2+1)\,\Gamma(k+m+\frac n2)},\qquad
  d_\nu^2=\frac{2^{2\lambda-1}\Gamma(\lambda)^2\,(m+2k)!\,(m+2k+\lambda)}
  {\pi\,\Gamma(m+2k+2\lambda)} .$$
  These are orthonormal bases, $R\eta_\nu=s_\nu\zeta_\nu$ with
  $$s_\nu=2\pi^{(n-1)/2}\Bigl[\frac{(m+2k)!\,\Gamma(k+m+\lambda)\,
  \Gamma(k+1+\lambda-\frac n2)}{k!\,\Gamma(m+2k+2\lambda)\,
  \Gamma(k+m+\frac n2)}\Bigr]^{1/2},$$
  so $Rf=\sum_\nu s_\nu(f,\eta_\nu)\zeta_\nu$ and
  $f=\sum_\nu s_\nu^{-1}(Rf,\zeta_\nu)\eta_\nu$, in norm.

## 15. The continuous wavelet transform

The continuous wavelet transform analyses $f\in L^2(\mathbb R)$ by translates
and dilates of one admissible function. Fourier transforms are those of the
preamble, $\hat f(\xi)=\int f(t)e^{-2\pi it\xi}dt$. The admissibility constant
is unchanged by the rescalings between Fourier normalizations, since
$d\xi/|\xi|$ is dilation invariant. The second half of the section treats the
Bessel wavelet transform, built on the Hankel transform $h_\mu$ in the form
$h_\mu f(y)=\int_0^\infty(xy)^{1/2}J_\mu(xy)f(x)\,dx$.

* **15.1. Admissible wavelets.** A wavelet is a $\psi\in L^2(\mathbb R)$ with
  $$C_\psi=\int_{\mathbb R}\frac{|\hat\psi(\xi)|^2}{|\xi|}\,d\xi<\infty .$$
  If also $\psi\in L^1(\mathbb R)$, then $\hat\psi$ is continuous and
  admissibility forces $\hat\psi(0)=\int\psi=0$. Conversely, if
  $\psi\in L^1\cap L^2$, $\int|t\psi(t)|\,dt<\infty$ and $\int\psi=0$, then
  $\psi$ is admissible. If $\psi$ is a wavelet and $\phi\in L^1(\mathbb R)$ is
  bounded, then $\psi*\phi$ is a wavelet.

* **15.2. Wavelet family.** For $a\in\mathbb R\setminus\{0\}$, $b\in\mathbb R$,
  $\psi_{a,b}(t)=|a|^{-1/2}\psi\bigl((t-b)/a\bigr)$. Then
  $\|\psi_{a,b}\|_2=\|\psi\|_2$ and
  $\widehat{\psi_{a,b}}(\xi)=|a|^{1/2}e^{-2\pi ib\xi}\hat\psi(a\xi)$.

* **15.3. Continuous wavelet transform.** For $f\in L^2(\mathbb R)$,
  $$W_\psi f(a,b)=\langle f,\psi_{a,b}\rangle
  =|a|^{-1/2}\int_{\mathbb R}f(t)\,\overline{\psi\Bigl(\frac{t-b}a\Bigr)}\,dt
  =|a|^{1/2}\int_{\mathbb R}\hat f(\xi)\,\overline{\hat\psi(a\xi)}\,e^{2\pi ib\xi}\,d\xi .$$
  It is linear in $f$, conjugate linear in $\psi$, continuous in $(a,b)$, and
  $|W_\psi f(a,b)|\le\|f\|_2\|\psi\|_2$. For $c\in\mathbb R$ and $s>0$,
  $W_\psi[f(\cdot-c)](a,b)=W_\psi f(a,b-c)$ and
  $W_\psi[s^{-1/2}f(\cdot/s)](a,b)=W_\psi f(a/s,b/s)$.

* **15.4. Isometry (Parseval formula).** For $f,g\in L^2(\mathbb R)$ and a
  wavelet $\psi$,
  $$\int_{\mathbb R\setminus\{0\}}\int_{\mathbb R}W_\psi f(a,b)\,
  \overline{W_\psi g(a,b)}\,\frac{db\,da}{a^2}=C_\psi\,\langle f,g\rangle .$$
  Thus $C_\psi^{-1/2}W_\psi$ is an isometry of $L^2(\mathbb R)$ into
  $L^2\bigl((\mathbb R\setminus\{0\})\times\mathbb R,\,a^{-2}da\,db\bigr)$. If
  $\int_0^\infty|\hat\psi(\xi)|^2\xi^{-1}d\xi
  =\int_0^\infty|\hat\psi(-\xi)|^2\xi^{-1}d\xi$, for example if $\psi$ is
  real-valued, the same holds over $a>0$ alone with $C_\psi$ replaced by
  $C_\psi/2$.

* **15.5. Inversion formula.** For $f\in L^2(\mathbb R)$,
  $$f=\frac1{C_\psi}\int_{\mathbb R\setminus\{0\}}\int_{\mathbb R}
  W_\psi f(a,b)\,\psi_{a,b}\,\frac{db\,da}{a^2},$$
  the integral converging weakly in $L^2(\mathbb R)$: pairing both sides with
  any $g\in L^2$ gives 15.4.

* **15.6. Reproducing kernel and range.** The range of $W_\psi$ on
  $L^2(\mathbb R)$ is a closed subspace of
  $L^2\bigl((\mathbb R\setminus\{0\})\times\mathbb R,a^{-2}da\,db\bigr)$
  with reproducing kernel
  $K(a',b';a,b)=C_\psi^{-1}\langle\psi_{a,b},\psi_{a',b'}\rangle$: every
  $F=W_\psi f$ satisfies
  $$F(a',b')=\int\!\!\int F(a,b)\,K(a',b';a,b)\,\frac{db\,da}{a^2}.$$
  A function $F$ in that $L^2$ space lies in the range if and only if it
  satisfies this identity. The kernel is not a delta function; the family
  $\{\psi_{a,b}\}$ is redundant.

* **15.7. Haar wavelet.** $\psi=\mathbf 1_{[0,1/2)}-\mathbf 1_{[1/2,1)}$ has
  $\int\psi=0$, $\|\psi\|_2=1$,
  $|\hat\psi(\xi)|=\sin^2(\pi\xi/2)/(\pi|\xi|/2)$, and $C_\psi=2\log2$. It is
  well localized in $t$ but $\hat\psi$ decays only like $|\xi|^{-1}$.

* **15.8. Mexican hat wavelet.**
  $\psi(t)=(1-t^2)e^{-t^2/2}=-\frac{d^2}{dt^2}e^{-t^2/2}$ is real, even and
  smooth, with two vanishing moments ($\int\psi=\int t\psi=0$, and
  $\int t^2\psi\ne0$). Its transform is
  $\hat\psi(\xi)=\sqrt{2\pi}\,(2\pi\xi)^2e^{-2\pi^2\xi^2}$ and $C_\psi=2\pi$.

* **15.9. Morlet wavelet (admissibility caveat).** The Morlet or Gabor
  function $\psi(t)=e^{i\omega_0t-t^2/2}$, $\omega_0\in\mathbb R$, has
  $\hat\psi(0)=\sqrt{2\pi}\,e^{-\omega_0^2/2}\ne0$, so $C_\psi=\infty$ and it is
  not an admissible wavelet; the defect is numerically small for large
  $\omega_0$. The corrected function
  $\psi(t)=\bigl(e^{i\omega_0t}-e^{-\omega_0^2/2}\bigr)e^{-t^2/2}$ has
  $\int\psi=0$ and is admissible by 15.1.

* **15.10. Hankel transform and Hankel translation.** For $\mu\ge-\frac12$,
  $h_\mu$ is an isometry of $L^2(0,\infty)$ onto itself with $h_\mu^{-1}=h_\mu$.
  For $\mu>-\frac12$ and $x,y,z>0$ with $z\ne x+y$ and $z\ne|x-y|$, let
  (as an improper integral, absolutely convergent when $\mu>\frac12$)
  $$D_\mu(x,y,z)=\int_0^\infty t^{-\mu-1/2}(xt)^{1/2}J_\mu(xt)\,(yt)^{1/2}J_\mu(yt)\,
  (zt)^{1/2}J_\mu(zt)\,dt .$$
  Then $D_\mu\ge0$ and
  $\int_0^\infty(zt)^{1/2}J_\mu(zt)D_\mu(x,y,z)\,dz
  =t^{-\mu-1/2}(xt)^{1/2}J_\mu(xt)(yt)^{1/2}J_\mu(yt)$. The Hankel translate of $\psi$
  is $\psi(x,y)=\tau_x\psi(y)=\int_0^\infty\psi(z)D_\mu(x,y,z)\,dz$, and
  $$\psi(x,y)=\int_0^\infty(x\xi)^{1/2}J_\mu(x\xi)(y\xi)^{1/2}J_\mu(y\xi)\,
  \xi^{-\mu-1/2}\,h_\mu\psi(\xi)\,d\xi .$$

* **15.11. Bessel wavelet transform.** Let $\mu\ge-\frac12$. A Bessel wavelet
  is a real-valued $\psi\in L^2(0,\infty)$ with
  $$C_{\mu,\psi}=\int_0^\infty x^{-2\mu-2}\,|h_\mu\psi(x)|^2\,dx<\infty .$$
  For $f\in L^2(0,\infty)$, $b\ge0$ and $a>0$,
  $$B_\psi f(b,a)=a^{\mu-1/2}\int_0^\infty f(t)\,\psi\Bigl(\frac ta,\frac ba\Bigr)dt
  =\int_0^\infty(bx)^{1/2}J_\mu(bx)\,h_\mu f(x)\,x^{-\mu-1/2}\,h_\mu\psi(ax)\,dx .$$

* **15.12. Parseval and inversion for the Bessel wavelet transform.** For
  $f,g\in L^2(0,\infty)$,
  $$\int_0^\infty\int_0^\infty B_\psi f(b,a)\,\overline{B_\psi g(b,a)}\,
  \frac{db\,da}{a^{2\mu+2}}=C_{\mu,\psi}\,\langle f,g\rangle ,$$
  and, weakly in $L^2(0,\infty)$,
  $$f(t)=\frac1{C_{\mu,\psi}}\int_0^\infty\int_0^\infty B_\psi f(b,a)\,
  \psi\Bigl(\frac ta,\frac ba\Bigr)\frac{db\,da}{a^{\mu+5/2}} .$$

## 16. The Weinstein transform

The Weinstein transform is the Fourier transform in the first $d-1$
variables combined with the Hankel transform in the last, adapted to the
Weinstein operator. Throughout, $d\ge2$,
$\mathbb R^d_+=\mathbb R^{d-1}\times(0,\infty)$, $x=(x',x_d)$ with
$x'\in\mathbb R^{d-1}$ and $x_d>0$, and $\alpha>-\frac12$. The source uses the
kernel $e^{-ix'\cdot\xi'}$; the factor $(2\pi)^{-(d-1)/2}$ in the measure makes
the transform unitary.

* **16.1. Measure and function spaces.** Let
  $$d\mu_\alpha(x)=A_\alpha\,x_d^{2\alpha+1}\,dx,\qquad
  A_\alpha=\frac1{(2\pi)^{(d-1)/2}\,2^\alpha\,\Gamma(\alpha+1)},$$
  and let $L^p_\alpha$ be the $L^p$ space of $\mu_\alpha$ on $\mathbb R^d_+$.
  The space $\mathcal S_*$ of restrictions to $\mathbb R^d_+$ of the functions
  $\varphi\in\mathcal S(\mathbb R^d)$ that are even in $x_d$ (so that
  $\sup(1+|x|^2)^q|D^\beta\varphi(x)|<\infty$ for all $q,\beta$) is contained in
  $L^p_\alpha$ for $1\le p\le\infty$ and dense in $L^p_\alpha$ for
  $1\le p<\infty$.

* **16.2. Weinstein operator.**
  $$\Delta_\alpha=\sum_{j=1}^{d}\frac{\partial^2}{\partial x_j^2}
  +\frac{2\alpha+1}{x_d}\frac{\partial}{\partial x_d}
  =\Delta_{x'}+L_\alpha,\qquad
  L_\alpha=\frac{\partial^2}{\partial x_d^2}+\frac{2\alpha+1}{x_d}\frac{\partial}{\partial x_d},$$
  the Laplacian in $x'$ plus the Bessel operator in $x_d$.

* **16.3. Normalized Bessel function.** For $\alpha>-\frac12$ and
  $z\in\mathbb C$,
  $$\mathcal J_\alpha(z)=\Gamma(\alpha+1)\sum_{k=0}^\infty
  \frac{(-1)^k(z/2)^{2k}}{k!\,\Gamma(\alpha+k+1)}
  =\Gamma(\alpha+1)\Bigl(\frac2z\Bigr)^\alpha J_\alpha(z)
  =\frac{2\Gamma(\alpha+1)}{\sqrt\pi\,\Gamma(\alpha+\frac12)}
  \int_0^1(1-t^2)^{\alpha-1/2}\cos(zt)\,dt .$$
  It is even and entire, $\mathcal J_\alpha(0)=1$,
  $|\mathcal J_\alpha(x\zeta)|\le e^{|\mathrm{Im}\,\zeta|\,|x|}$ and
  $|\frac{d^k}{d\zeta^k}\mathcal J_\alpha(x\zeta)|\le|x|^ke^{|\mathrm{Im}\,\zeta|\,|x|}$
  for real $x$, and $|\mathcal J_\alpha(x\zeta)|\le1$ for all real $x$ if and
  only if $\zeta$ is real. ($\mathcal J_\alpha$ is not DLMF's spherical
  Bessel function.)

* **16.4. Weinstein kernel.** For $\xi=(\xi',\xi_d)\in\mathbb C^d$ the system
  $\partial_{x_k}^2u=-\xi_k^2u$ ($1\le k\le d-1$), $L_\alpha u=-\xi_d^2u$, with
  $u(0)=1$, $\partial_{x_d}u(0)=0$ and $\partial_{x_k}u(0)=-i\xi_k$, has the
  unique solution
  $$\Lambda_\alpha(x,\xi)=e^{-ix'\cdot\xi'}\,\mathcal J_\alpha(x_d\xi_d).$$
  It satisfies $\Delta_{\alpha,x}\Lambda_\alpha(x,\xi)=-(\xi_1^2+\cdots+\xi_d^2)
  \Lambda_\alpha(x,\xi)$, $\Lambda_\alpha(x,\xi)=\Lambda_\alpha(\xi,x)$,
  $\Lambda_\alpha(0,\xi)=1$, and $|\Lambda_\alpha(x,\xi)|\le1$ for real $x,\xi$.

* **16.5. Weinstein transform.** For $\varphi\in L^1_\alpha$ and
  $\xi\in\mathbb R^d_+$,
  $$\mathcal F_\alpha\varphi(\xi)=\int_{\mathbb R^d_+}\Lambda_\alpha(x,\xi)\,
  \varphi(x)\,d\mu_\alpha(x).$$
  $\mathcal F_\alpha\varphi$ is continuous,
  $\|\mathcal F_\alpha\varphi\|_\infty\le\|\varphi\|_{L^1_\alpha}$, and
  $\int\mathcal F_\alpha\varphi\,\psi\,d\mu_\alpha=\int\varphi\,\mathcal F_\alpha\psi\,d\mu_\alpha$
  for $\varphi,\psi\in L^1_\alpha$. By density of $\mathcal S_*$, moreover
  $\mathcal F_\alpha\varphi(\xi)\to0$ as $|\xi|\to\infty$ (Riemann–Lebesgue).

* **16.6. Inversion.** If $\varphi\in L^1_\alpha$ and
  $\mathcal F_\alpha\varphi\in L^1_\alpha$, then for almost every $x$
  $$\varphi(x)=\int_{\mathbb R^d_+}e^{ix'\cdot\xi'}\mathcal J_\alpha(x_d\xi_d)\,
  \mathcal F_\alpha\varphi(\xi)\,d\mu_\alpha(\xi).$$
  $\mathcal F_\alpha$ is a topological isomorphism of $\mathcal S_*$ onto itself
  with $\mathcal F_\alpha^{-1}\varphi(\xi)=\mathcal F_\alpha\varphi(-\xi',\xi_d)$.

* **16.7. Gaussian.** For $t>0$,
  $$\mathcal F_\alpha\bigl[e^{-t|x|^2}\bigr](\xi)
  =(2t)^{-(\alpha+\frac{d+1}2)}\,e^{-|\xi|^2/(4t)} .$$

* **16.8. Plancherel theorem.** For $\varphi,\psi\in\mathcal S_*$,
  $\int\varphi\bar\psi\,d\mu_\alpha=\int\mathcal F_\alpha\varphi\,
  \overline{\mathcal F_\alpha\psi}\,d\mu_\alpha$, and $\mathcal F_\alpha$
  extends to an isometric isomorphism of $L^2_\alpha$ onto itself.

* **16.9. Operational rule.** For $\varphi\in\mathcal S_*$ and $k\ge0$,
  $\mathcal F_\alpha[\Delta_\alpha^k\varphi](\xi)=(-1)^k|\xi|^{2k}\mathcal F_\alpha\varphi(\xi)$
  and $\Delta_{\alpha,\xi}^k\mathcal F_\alpha\varphi=\mathcal F_\alpha[(-1)^k|x|^{2k}\varphi]$.

* **16.10. Weinstein translation.** For $x\in\mathbb R^d_+$ and suitable
  $\varphi$, set
  $$\tau_x\varphi(y)=\frac{\Gamma(\alpha+1)}{\sqrt\pi\,\Gamma(\alpha+\frac12)}
  \int_0^\pi\varphi\Bigl(x'+y',\sqrt{x_d^2+y_d^2+2x_dy_d\cos\vartheta}\Bigr)
  \sin^{2\alpha}\vartheta\,d\vartheta .$$
  Then $\tau_x$ is positive, $\tau_x1=1$, $\|\tau_x\varphi\|_{L^p_\alpha}\le
  \|\varphi\|_{L^p_\alpha}$, and for $\varphi\in L^1_\alpha$
  $$\mathcal F_\alpha(\tau_x\varphi)(\xi)=e^{ix'\cdot\xi'}\mathcal J_\alpha(x_d\xi_d)\,
  \mathcal F_\alpha\varphi(\xi).$$

* **16.11. Weinstein convolution.** For $\varphi,\psi\in L^1_\alpha$,
  $$\varphi*_\alpha\psi(x)=\int_{\mathbb R^d_+}\tau_x\varphi(-y',y_d)\,\psi(y)\,
  d\mu_\alpha(y)$$
  is in $L^1_\alpha$ and $\mathcal F_\alpha(\varphi*_\alpha\psi)=\mathcal F_\alpha\varphi\,
  \mathcal F_\alpha\psi$. Young's inequality holds: if $p,q,r\in[1,\infty]$
  with $1/p+1/q-1/r=1$, then
  $\|\varphi*_\alpha\psi\|_{L^r_\alpha}\le\|\varphi\|_{L^p_\alpha}\|\psi\|_{L^q_\alpha}$.

## Reference guide

The [bibliography](SFIT-bib.md) lists the main texts, monographs and tables.
Locators use the printed pagination of the copies in `References/`, read
from the running heads; the offset between printed page and file page
changes within several of the books. Grafakos is the third edition of
*Classical Fourier Analysis*, Debnath–Bhatta the third edition (2015
printing), Davies the third edition, and Natterer the 2001 SIAM reprint.
Helgason is cited by the pages of *Integral Geometry and Radon Transforms*
(2010); *The Radon Transform* (1999) uses the same theorem numbers.
Where a source uses another normalization of a transform, the statement
here is converted to the normalization of the preamble, and the conversion
is noted below. Source misprints are recorded at the item they affect.

### 1. The Fourier transform on L¹ and the Schwartz space

Grafakos and Stein–Shakarchi use the normalization of this synopsis.
Serov uses $(2\pi)^{-n/2}\int e^{-ix\cdot\xi}f$; Debnath–Bhatta and
Bochner–Chandrasekharan use kernels $e^{\pm ikx}$ with various constant
factors; Oberhettinger tabulates $g_c(y)=\int_0^\infty f(x)\cos(xy)\,dx$
and $\int f(x)e^{ixy}dx$, so that for even $f$ one has
$\hat f(\xi)=2g_c(2\pi\xi)$. All formulas above were converted to the
present normalization.

Item 1.1 is Grafakos, Definition 2.2.8, p. 108, Proposition 2.2.11 (1)–(5),
pp. 109–110, extended to $L^1$ on p. 113, and Exercise 2.2.6(a), p. 117;
also Bochner–Chandrasekharan, Chapter I, §1, p. 1. Item 1.2 is Grafakos,
Proposition 2.2.17, p. 114, Serov, Theorem 17.4, p. 144, Stein–Shakarchi,
Exercise 5, p. 162, and Bochner–Chandrasekharan, Chapter I, §2, p. 3.
Item 1.3 is Grafakos, Exercise 2.2.6(b), p. 117, and for Schwartz functions
Theorem 2.2.14 (1), p. 112, and Stein–Shakarchi, Proposition 1.8, p. 140.
Item 1.4 is Grafakos, Proposition 2.2.11 (12), pp. 110–111, with the
extension to $L^1$ on p. 113, and Bochner–Chandrasekharan, Chapter I, §3,
p. 5. Item 1.5 is Grafakos, Proposition 2.2.11 (6)–(8) and (13), pp.
109–110, Corollary 2.2.12, p. 111, and Remark 2.2.10, p. 109; also
Stein–Shakarchi, Proposition 1.2, p. 136.

Item 1.6 is Grafakos, Proposition 2.2.11 (9)–(10), p. 110, and Exercise
2.4.1, p. 143; also Stein–Shakarchi, Proposition 1.2, p. 136. The
statement in 1.6 that the derivative formula holds under the decay
hypothesis follows from the dominated-convergence argument in the proof of
Proposition 2.2.11 (10); the exercise itself asserts only the smoothness.
Item 1.7 is Grafakos, Proposition 2.2.7, Proposition 2.2.11 (11),
Theorem 2.2.14 and Corollary 2.2.15, pp. 107–113, and Stein–Shakarchi,
Theorems 1.3 and 1.9, Corollary 1.10, Proposition 1.11 and Theorem 1.12,
pp. 137–143. Item 1.8 is Grafakos, Example 2.2.9 and Remark 2.2.10, pp.
108–109, Stein–Shakarchi, Theorem 1.4 and Corollary 1.5, pp. 138–139, and,
for complex $a$, Serov, Example 18.23(3), p. 160, where it is obtained by
analytic continuation in $a$.

Item 1.9 is Grafakos, Exercise 2.2.6(c) and Exercise 2.2.7(b), p. 117, and
Bochner–Chandrasekharan, Chapter I, §§5–6, pp. 10–11; the uniqueness
statement is the case $\hat f=0$ of the inversion together with Chapter I,
§6. Item 1.10 is Debnath–Bhatta, Theorem 2.2.1, p. 17, which assumes
"Dirichlet's conditions" and absolute integrability; the bounded-variation
form stated here is the usual Jordan criterion, and the limit must be taken
symmetrically.

Item 1.11 is Grafakos, Appendix B.5, p. 577, Serov, Lemma 21.1, p. 193, and
Bochner–Chandrasekharan, Chapter II, §7, p. 67; see also Stein–Shakarchi,
Chapter 6, Corollary 2.3, p. 182, and Sneddon, §2-14, p. 79. Serov
assumes $f\in L^1$, as here, and writes the result as
$|\xi|^{1-n/2}\int_0^\infty f_1(r)r^{n/2}J_{(n-2)/2}(r|\xi|)\,dr$ in his
normalization. Item 1.12 is Grafakos, Appendix B.5, pp. 577–578, which
computes $m_\lambda^\vee$; since $m_\lambda$ is even the same formula gives
$\widehat{m_\lambda}$. The case $n=1$ is also Oberhettinger, Table I, entry
2.8, p. 8. The converse statement on $J_0$ is Davies, §7.1, example (iv),
p. 115.

Item 1.13 is Grafakos, Exercise 2.2.11(b), p. 118, and Exercise 2.4.6, p.
144, for the semigroup property; the one-dimensional case is
Stein–Shakarchi, Lemma 2.4, p. 150. Item 1.14 is Oberhettinger, Table I,
entry 2.7, p. 8, stated there for $\mathrm{Re}\,\nu>-\frac12$; the
integrand is in $L^1$ only for $\mathrm{Re}\,\nu>0$. Item 1.15 is
Grafakos, Exercise 2.4.4, p. 143, for the self-duality, Oberhettinger,
Table I, entries 7.1, 7.5 and 7.7, p. 33, and Stein–Shakarchi, Problem
3(c), p. 171, for the last pair. Item 1.16 is Stein–Shakarchi, Exercise 2,
pp. 161–162, and Exercise 16, p. 165, for the Dirichlet kernel.

### 2. The Fourier transform on L² and Lᵖ

Item 2.1 is Grafakos, §2.2.4, pp. 113–114, with Exercise 2.2.8, p. 117,
Serov, Theorem 17.5, p. 145, and Bochner–Chandrasekharan, Chapter IV, §2,
p. 105. Item 2.2 is Grafakos, pp. 113–114, and Theorem 2.2.14, pp.
111–112, extended by density; $\mathcal F^4=I$ is Stein–Shakarchi, Exercise
6, p. 163. Item 2.3 is Grafakos, p. 114 and Proposition 2.2.16, p. 114, and
Serov, Theorem 17.8, p. 148; in Serov's normalization the constant reads
$(2\pi)^{-n(1/p-1/2)}$. The sharp constant is recorded in Grafakos,
Historical Notes to Chapter 2, p. 171, attributed to Beckner and, for $p'$
an even integer, to Babenko; the extracted text there reads "when $p$ is an
even integer", which can only refer to the dual exponent.

Item 2.4 is Grafakos, Exercise 2.2.13, p. 118, Stein–Shakarchi, Theorem
4.1, p. 158, and, for the $L^2$ hypotheses, Debnath–Bhatta, Theorem 2.9.1,
p. 66. Stein–Shakarchi print the equality condition as $|A|^2=\sqrt{2B/\pi}$,
which agrees with the normalization $\int|f|^2=1$.

Item 2.5 is Stein–Shakarchi, Problem 7, p. 173, with Exercise 23, pp.
168–169, for the operator $-d^2/dx^2+x^2$. Stein–Shakarchi prove
completeness only in the form stated (orthogonality to all $h_k$ forces a
Schwartz function to vanish); that the normalized $h_k$ form an orthonormal
basis of $L^2(\mathbb R)$ is the standard strengthening and is not stated
in the cited sources. Item 2.6 is Grafakos, Exercise 2.2.3, p. 116, and
Stein–Shakarchi, Exercise 6, p. 163.

Item 2.7 is Stein–Shakarchi, Exercise 21, pp. 167–168, for continuous $f$
on $\mathbb R$, and Grafakos, Theorem 2.3.21, p. 129, applied to the
compactly supported distribution $f$. Items 2.8, 2.9 and 2.10 are Zayed,
Theorems 12.19, 12.18 and 12.17, pp. 242–243, after Paley and Wiener;
Zayed's transform is $(2\pi)^{-1/2}\int f(t)e^{itw}dt$ (Definition 12.1,
p. 222), so his type $\sigma$ and strip width correspond to $2\pi R$ and to
the factor $e^{2\pi a|\xi|}$ here. With Zayed's kernel $e^{itw}$,
analyticity in the upper half-plane corresponds to $\hat f(w)=0$ for
$w>0$, whereas Theorem 12.18 prints $\hat f(w)=0$ for $w<0$; the sign in
2.9 has been checked against the example $f(x)=(x+i)^{-1}$ and against
Serov, Example 17.11, p. 151.

Item 2.11 is Stein–Shakarchi, Exercise 20, p. 167; see also
Debnath–Bhatta, §2.7, p. 51. "Moderate decrease" in Stein–Shakarchi means
continuity together with the bound $A(1+x^2)^{-1}$.

Items 2.12–2.15 use the normalization above, under which
$\mathcal F_c$ and $\mathcal F_s$ are their own inverses. Debnath–Bhatta,
(2.13.1)–(2.13.4), p. 98, use $\sqrt{2/\pi}\int_0^\infty f(x)\cos kx\,dx$,
which equals $(2\pi)^{-1/2}\mathcal F_cf(k/2\pi)$; Davies, (7.4), pp.
112–113, uses $2\int_0^\infty f(t)\cos\omega t\,dt$ with inverse factor
$1/\pi$; Sneddon, §§2-4 and 2-5, pp. 42–44, uses Debnath–Bhatta's
normalization. Item 2.12 is the even and odd case of item 1.10, as in
Debnath–Bhatta, (2.2.8)–(2.2.9), p. 18. Item 2.13 is Sneddon, §2-10, p. 61,
and Debnath–Bhatta, Theorem 2.14.1 and (2.14.9), pp. 101–102; the $L^2$
extension follows from 2.1 applied to even and odd extensions. Item 2.14
is Debnath–Bhatta, Theorem 2.14.2, pp. 101–102, whose (2.14.7) carries the
factor $(2\pi)^{-1/2}$ of their normalization. Item 2.15 is
Debnath–Bhatta, Example 2.13.1, pp. 98–99, and the two inverse pairs that
follow it.

### 3. Tempered distributions and Poisson summation

Item 3.1 is Grafakos, Definition 2.3.7, p. 123, and Proposition 2.3.22 (3),
(10) and (15), pp. 130–131; also Serov, Theorem 18.21 and Remark 18.22, pp.
159–160. Item 3.2 is Grafakos, Proposition 2.3.22, pp. 130–131, with
Theorem 2.3.20, p. 127, for $f*u$. Item 3.3 is Grafakos, Examples 2.3.8 and
2.3.9, pp. 123–124; the formulas for $\hat1$, exponentials and $x^\alpha$
follow from these by Proposition 2.3.22 (6), (9) and (10). Serov,
Example 18.23, p. 160, and Exercise 18.7(5), p. 163, give the same facts in
his normalization. Item 3.4 is Grafakos, Proposition 2.4.1, p. 134,
Corollaries 2.4.2 and 2.4.3, p. 135, and Exercise 2.4.2, p. 143; also
Serov, Corollary 18.24, p. 161.

Item 3.5 is Grafakos, Exercise 2.3.9, pp. 132–133, and Serov, Definition
21.5 and Lemma 21.6, pp. 195–196. Item 3.6 is Grafakos, Definition 2.4.5,
p. 137, and Theorem 2.4.6, p. 138; the special case for $|x|^{-\alpha}$ is
obtained by dividing out the normalizing constants, and the value of
$u_{-n}$ is the case $z=0$ of the theorem combined with $\hat1=\delta_0$.

Item 3.7 is Grafakos, (5.1.1), p. 314, and (5.1.12), p. 317, which state
$\widehat{W_0}=-i\,\mathrm{sgn}\,\xi$ for $W_0=\pi^{-1}\mathrm{p.v.}(1/x)$,
and Serov, Exercise 18.6, p. 161, Definition 18.25 and Example 18.26, pp.
161–162, and Exercise 18.8, p. 163. Serov's constants
$-i\sqrt{\pi/2}$ and $-i\sqrt{2\pi}$ belong to his normalization; the
Sokhotski–Plemelj relations $1/(x\pm i0)=\mathrm{p.v.}(1/x)\mp i\pi\delta$
are normalization-free. The forms for $\mathrm{sgn}$ and $\mathbf 1_{[0,\infty)}$ follow from
the first identity by 3.1.

Item 3.8 is Grafakos, Theorem 2.3.21, p. 129, and Exercise 2.3.6, p. 132.
Item 3.9 is Zayed, Theorem 12.28, p. 253, after Gel'fand–Shilov, stated
there in one variable as "exponential type at most $\sigma$" and "does not
grow on the real axis more rapidly than $|x|^p$"; the equivalent bound on
$\mathbb C$ follows by the Phragmén–Lindelöf principle. Item 3.10 is
Grafakos, Exercise 2.3.11, p. 133.

Item 3.11 is Grafakos, Theorem 3.2.8, pp. 187–188, Stein–Shakarchi,
Theorem 3.1, p. 154, with the remark on moderate decrease on p. 155, and,
for the $L^1$ statement, Debnath–Bhatta, Theorem 2.6.1, pp. 46–47, in
period $2a$ on the line, together with the norm computation in the proof
of Grafakos, Theorem 3.2.8. In Debnath–Bhatta the displayed coefficient
formula after Theorem 2.6.1 writes $e^{-inx}$ where the period-$2a$
exponential $e^{-in\pi x/a}$ of (2.6.8) is meant. Item 3.12 is Bracewell,
"The shah symbol is its own Fourier transform", p. 214, where it is
derived through defining sequences of Gaussians; the distributional
statement is equivalent to 3.11 for Schwartz functions.

Item 3.13 is Stein–Shakarchi, Theorem 3.2, p. 155, proved there for real
$s>0$ with a remark that it persists for $\mathrm{Re}\,s>0$; the
shifted form is 3.11 applied to $e^{-\pi tx^2}$ with 1.8. Item 3.14 is
Stein–Shakarchi, p. 155, and Exercise 18, p. 166. Item 3.15 is
Stein–Shakarchi, Exercise 15, p. 165, and Exercise 19, p. 166; the value
$\coth\pi t$ is the closed form of $2/(1-e^{-2\pi t})-1$ in Exercise 19(b).

### 4. The Laplace transform: convergence, analyticity and inversion

Doetsch is the 1974 English translation of the second German edition, cited
by its printed pages; Arendt–Batty–Hieber–Neubrander (ABHN) is the second
edition. ABHN write $\hat f(\lambda)$ and use $\mathrm{abs}(f)$ for the
abscissa of (simple) convergence, not of absolute convergence; Doetsch
writes $\mathfrak L_{\mathrm I}$ and $\mathfrak L_{\mathrm{II}}$ for the one-
and two-sided transforms and uses the Fourier kernel $e^{-iyt}$ without a
factor $2\pi$, so his inversion and Parseval formulas carry $1/(2\pi)$ and
$dy$; here $y=2\pi\xi$.

Item 4.1 is Doetsch, Theorem 3.4 (Fundamental Theorem), p. 16, and Theorem
3.5 with the two examples, p. 17, and ABHN, Proposition 1.4.1 and Example
1.4.2, p. 28. Item 4.2 is Doetsch, Theorems 3.1–3.3, pp. 13–15; the example
converging everywhere and absolutely nowhere is Doetsch, p. 18. The
equality $\sigma_a=\sigma_c$ for $f\ge0$ is immediate from the definitions.
Item 4.3 is ABHN, Theorem 1.4.3, p. 29. Item 4.4 is Doetsch, Theorem 6.1,
p. 26, and Theorem 6.2, p. 28, and ABHN, Theorem 1.5.1, p. 32. Item 4.5 is
ABHN, Theorem 1.5.3, p. 34, and Corollary 2.7.2, p. 90; the example
$e^t\sin e^t$ with abscissa of holomorphy below $\sigma_c$ is ABHN, Example
1.5.2, p. 32.

Item 4.6 is Doetsch, Theorem 23.2 with its Supplement, p. 141, Theorems
23.6 and 23.7, pp. 145–146, and Theorem 23.8, p. 147. Item 4.7 is Doetsch,
Theorem 5.1, p. 21, Theorems 5.4–5.6, p. 24, and ABHN, Proposition 1.7.2 and
Theorem 1.7.3, p. 40. Item 4.8 is Doetsch, Theorem 7.1, p. 31, Theorem 7.2,
p. 32, Theorem 7.5, p. 35, and Theorem 7.7, p. 36. Item 4.9(a) is Doetsch,
Theorem 8.1, pp. 36–37; item 4.9(b) is Doetsch, Theorems 9.1 and 9.2,
pp. 40–41, and Theorem 9.3 with its Addendum, pp. 42–43; the hypothesis is
written here as local absolute continuity, which is Doetsch's notion of a
generalized derivative in Theorem 9.2. Item 4.10 is Doetsch, Theorem 10.1,
p. 46, Theorem 10.2, p. 47, and Theorem 10.4, p. 50; the counterexample
$J_0*J_0=\sin$ is Doetsch, p. 56.

Item 4.11 is Doetsch, Chapter 24, pp. 155–156, where the relation with the
Fourier transform is his formula (24.13) on p. 156; it is restated here in
the normalization $e^{-2\pi ix\xi}$. Item 4.12 is Doetsch, Theorem 24.3,
p. 157 (two-sided) and Theorem 24.4, pp. 157–158 (one-sided), with the
Fourier inversion theorem behind them in Theorem 24.2, p. 154; the residue
form is Schiff, Theorem 4.3 and Corollary 4.4, p. 157, whose remark there
refers back to Doetsch, Theorem 24.4. ABHN, Theorem 2.3.4, p. 75, gives the
corresponding integrated inversion for Laplace–Stieltjes transforms of
Lipschitz functions. Item 4.13 is Doetsch, Theorem 27.1, p. 179. Item 4.14
is Doetsch, Theorem 27.3, p. 181. Item 4.15 is ABHN, Theorem 1.7.7
(Post–Widder), p. 42, stated there for Banach-space-valued $f$; Widder's
1941 monograph in `References/` is an image scan and is not cited. Item
4.16 is Doetsch, Theorem 31.7, pp. 210–211, and Theorem 31.8, p. 212; both
integrability hypotheses of the two-sided case are those of Theorem 31.7.

### 5. The Laplace transform: Abelian and Tauberian theorems and transform pairs

Item 5.1 is Doetsch, Theorems 33.3–33.5 with the counterexample, p. 226, and
ABHN, Proposition 4.1.4(b), p. 246; the elementary form is Schiff, Theorem
2.34 (Initial-Value Theorem), p. 88, and Debnath–Bhatta, Theorem 3.8.1,
pp. 181–182. Debnath–Bhatta call these initial and final value theorems
"Tauberian theorems" (§3.8, p. 181); they are Abelian theorems. Their
Theorem 3.8.1(iii) has a misprint: the term $s^n\bar f(s)$ should read
$s^nf(0)$, so that the bracket is $s^{n+1}\bar f(s)-s^nf(0)-\cdots-
sf^{(n-1)}(0)$. In item 5.1 the derivative form is obtained here by
applying the initial value theorem to $\mathcal L[f^{(n)}]$ and rewriting it
with item 4.9(b). Item 5.2 is Doetsch, Theorem 33.6, p. 227. Item 5.3 is
Doetsch, Theorem 33.7, p. 228, with the remark on convergent series after
Theorem 33.8, p. 228; the exponentially bounded form is Debnath–Bhatta,
Watson's Lemma, p. 185, and Davies, §2.4, pp. 33–35.

Item 5.4 is Doetsch, Theorem 34.1, p. 231, Theorem 34.2, p. 232, and Theorem
34.3 with the counterexample $\sin t$, p. 233, and ABHN, Definition 4.1.1,
p. 244, and Theorem 4.1.2(c),(d), p. 245; the elementary form is Schiff,
Theorem 2.36 (Terminal-Value Theorem), p. 89, and Debnath–Bhatta, Theorem
3.8.2, p. 183, which is restricted there to rational transforms. Item 5.5
is ABHN, Theorem 4.2.9 (Hardy–Littlewood), p. 253. Item 5.6 is ABHN,
Theorem 4.2.8 (Karamata), p. 251, whose statement is the Cesàro form; the
form with $\int_0^tg$ (with $g=t^{\beta}f$, $\rho=\beta+1$, $A=\Gamma(\rho)f_\infty$)
is the intermediate conclusion
$t^{-(\beta+1)}\int_0^ts^{\beta}f(s)\,ds\to f_\infty/(\beta+1)$ established in
its proof, pp. 251–252. The classical case $\rho=0$ is not covered there.
Item 5.7 is Doetsch, Theorem 37.1, pp. 254–255.

Item 5.8 is ABHN, Definition 2.7.3, p. 90, and Theorem 2.7.18 (Bernstein's
theorem), p. 100, applied with $X=\mathbb R$; ABHN state it with a
normalized increasing $f$, $f(0)=0$, $\omega(f)\le0$, and the Stieltjes
integral $\int_0^\infty e^{-\lambda t}\,df(t)$, which is the measure form
above. The complete monotonicity and logarithmic convexity of $\mathcal Lf$
for $f\ge0$ is Doetsch, Theorem 31.9, p. 212. Item 5.9 is ABHN, the
definition of $\|\cdot\|_W$ in §2.2, p. 68, Theorem 2.2.1, p. 69, and
Theorem 2.2.3, p. 72, together with the vector-valued Proposition 1.4.1,
Theorem 1.5.1, Theorem 1.7.3 and Theorem 1.7.7 cited under Section 4.
Item 5.10 is Schiff, Theorem 2.4, p. 48.

Item 5.11 is Schiff, formula (2.2), p. 42, for real $\nu>-1$ and $s>0$;
Doetsch, the corollary of Theorem 7.7, p. 36, for $e^{-dt}t^a$; and
Doetsch's table, p. 318, nos. 5, 14, 15, and p. 319, nos. 19, 20, 23, 24, 26,
27. The regions for complex $a$ are those of absolute convergence. Item 5.12
is Schiff, Example 2.2 and formula (2.6), pp. 43–44, and Doetsch's table,
p. 320, no. 37, where Doetsch's $C$ is Euler's constant (Doetsch, p. 316);
the $t^\nu\log t$ formula is Schiff, Exercises 2.1, Question 4, p. 47, stated
there as $\mathcal L(t^{v-1}\log t)=(\Gamma'(v)-\Gamma(v)\log s)/s^v$ for
$s>0$, $v>0$.

Item 5.13 is Doetsch's table, p. 319, nos. 32–34, and p. 320, no. 35;
Oberhettinger–Badii, Part I, formula 14.1, p. 134, which states the $J_\nu$
pair for $\mathrm{Re}\,\nu>-1$ and $\mathrm{Re}\,p>|\mathrm{Im}\,a|$ in their
variable $p$; Schiff, p. 98, for $J_0$; and Doetsch, p. 56, for
$J_0*J_0=\sin$. Schiff derives the $J_0$ pair by termwise transformation
only for $\mathrm{Re}\,s>|a|$; the pair holds for $\mathrm{Re}\,s>0$. The
$t^\nu J_\nu$ formula is Doetsch's no. 33,
$(s^2+a^2)^{-\nu-1/2}\leftrightarrow\sqrt\pi\,\Gamma(\nu+\frac12)^{-1}
(t/2a)^{\nu}J_\nu(at)$, solved for the transform. Item 5.14 is Doetsch's
table, p. 320, nos. 47 and 48. Item 5.15 is Doetsch's table, p. 320, nos.
49, 50 and 53, with the convolution identity on pp. 56–57. Item 5.16 is
Doetsch's table, p. 319, no. 25, and Schiff, Example 2.13, p. 57; Schiff
states the region $\mathrm{Re}\,s>1$, coming from his use of the shift rule,
but since $L_n$ is a polynomial the pair holds for $\mathrm{Re}\,s>0$.

### 6. The Mellin transform

Bardaro–Butzer–Mantellini–Schmeisser (BBMS) write the transform on the line
$c+i\mathbb R$ as $[f]^\wedge_{M_c}(c+it)$ and invert with
$(2\pi)^{-1}\int\cdots dt$; Paris–Kaminski (PK), Brychkov–Marichev–
Savischenko (BMS), Oberhettinger and Sneddon use $\int_0^\infty
x^{s-1}f(x)\,dx$ with complex inversion as here; Davies writes $(p-1)!$ for
$\Gamma(p)$; Debnath–Bhatta derive the transform from a Fourier transform
with the factor $(2\pi)^{-1/2}$. Item 6.1 is BBMS, Definition 6.1 and
Remark 6.2, p. 125, Lemma 6.3, p. 126, and Remark 6.7, p. 129, with the
order conditions of PK, (3.1.3)–(3.1.4), p. 80. Item 6.2 is PK, (3.1.2),
p. 80, BMS, Appendix I, p. 557, and Bertrand–Bertrand–Ovarlez in
Poularikas, (12.18), p. 12-3, which uses the same Fourier normalization;
the explicit formula with $g_\sigma$ is a restatement in the preamble's
normalization. Item 6.3 is BBMS, Lemma 6.4 and Theorem 6.5, pp. 126–127,
and Theorem 6.11, p. 131, together with PK, Lemmas 3.1 and 3.2 and the
examples following them, pp. 85–86.

Item 6.4 is BBMS, Proposition 6.8 and Corollary 6.9, pp. 129–130, PK,
(3.1.7)–(3.1.10), pp. 81–82, and Debnath–Bhatta, §8.3, (8.3.1)–(8.3.16),
pp. 371–374; the hypotheses for the derivative and integral rules are
stated here as integrability on the line plus vanishing boundary terms,
which is what the integrations by parts in those sources use. Item 6.5 is
BBMS, Definition 3.11, p. 57, Definition 3.19, p. 61, Definition 3.23,
p. 64, Theorem 6.10, p. 130, and Theorems 6.14 and 6.15, pp. 132–133; note that
$\Theta_c$ acts as multiplication by $c-s$, consistent with
$\mathcal M[xf'](s)=-sF(s)$. Item 6.6 is BBMS, Theorem 6.75, p. 174,
Theorem 6.77, p. 176, Remark 6.78, p. 177, and Theorem 6.79, p. 177, and the
bounded-variation form is PK, (3.1.6), p. 80, quoting Titchmarsh. Item 6.7
is Sneddon, §4-3, pp. 272–273, Oberhettinger, Introduction, p. 2, and
Bertrand–Bertrand–Ovarlez in Poularikas, Theorem 12.1, p. 12-3, with the
example of $\Gamma$ in several strips from their Example 12.5 and (12.30),
p. 12-4, and BMS, 2.2.1.2, p. 20.

Item 6.8 is BBMS, Definition 4.1, p. 91, Theorem 6.12, p. 131, and
Theorem 6.81 and Example 6.82, pp. 177–178; the product-kernel rule is
Debnath–Bhatta, (8.3.19), p. 374, and BMS, Appendix I, p. 559, whose
Example I.1, pp. 560–561, is the worked example. Item 6.9 is PK,
(3.1.11)–(3.1.14), p. 83, where the stated sufficient condition for
(3.1.11) is given, Sneddon, (4-4-1)–(4-4-2), pp. 275–276, and
Bertrand–Bertrand–Ovarlez in Poularikas, Corollary 12.1, p. 12-5. Item 6.10
is BBMS, Proposition 7.1, p. 201, Definition 7.2, p. 203, Theorem 7.10,
p. 206, and Proposition 7.6, p. 205; PK, (3.1.15), p. 84, states the Plancherel
identity for real $f$ only, which is unnecessary.

Item 6.11 is BMS, Appendix I, items 1–4, 8 and 9, pp. 557–558, and
Oberhettinger, Introduction, pp. 3–4; both state the relations formally,
and BMS carries the factors $\sqrt{2/\pi}$ on both sides of the cosine and
sine relations, which cancel. BMS, item 8, p. 558, prints the multiplier
of the one-sided Hilbert transform as
$\Gamma(s)\Gamma(1-s)/(\Gamma(s+\frac12)\Gamma(\frac12-s))=\cos(s\pi)$; the
gamma ratio equals $\cot\pi s$, not $\cos\pi s$, and the correct multiplier
for $\mathrm{p.v.}\int_0^\infty f(t)(t-x)^{-1}dt$ is $\pi\cot\pi s$, as
follows from $\mathcal M[(1-x)^{-1}](s)=\pi\cot\pi s$ (PK, p. 92).

Item 6.12 collects PK, (3.2.6), p. 88, (3.3.8)–(3.3.9), p. 91, p. 92 for
the principal-value and logarithmic pairs, and (3.3.27)–(3.3.28) with the
preceding transforms, pp. 94–95; BMS, 2.2.1.1–2.2.1.2, p. 20, and
2.1.2.3, p. 8; Sneddon, (4-1-7), (4-1-8), (4-1-12) and (4-1-13),
pp. 263–264; and the BBMS table, p. 478. Item 6.13 is BMS, 3.10.1.2,
p. 150, and 3.14.1.3, p. 204; the second Bessel pair is derived in PK,
p. 84, and BMS, Appendix I, p. 561, and $2K_0(2\sqrt x)$ is BMS, Appendix
I, p. 560, and PK, (3.3.35), p. 97. The statement that the Weber integral
converges absolutely only for $\mathrm{Re}\,s<\frac12$ follows from
$J_\nu(x)=O(x^{-1/2})$.

Item 6.14 is PK, §4.1.1, (4.1.1), p. 118, (4.1.6) and Müntz's formula
(4.1.11), pp. 119–120, where the formula is derived formally; the
bounded-variation hypothesis, which gives $x\sum_{n\ge1}f(nx)-F(1)=O(x)$ as
$x\to0^+$, is added here. Further sources are Sneddon, §4-7, (4-7-6) and (4-7-12), pp. 284–285,
Davies, §13.1, pp. 211–212, BMS, 2.2.4.1–2.2.4.2, p. 29, and BMS,
Appendix I, (I.6), p. 560. The continued pairs for $1/(e^x-1)$ are the
transform form of PK, (4.1.2)–(4.1.3), p. 118, with $f(x)=e^{-x}$,
$F(1)=1$, $f(0^+)=1$. The theta statement is PK, §4.1.2, (4.1.12)–(4.1.13),
pp. 120–121, with $a=\pi x$; the functional equation is PK, (4.1.4),
p. 118, and its equivalence with the theta transformation is noted in
BBMS, §6.10, p. 196. In the text after (4.1.13), PK say that the poles of
$\Gamma(\frac s2)$ are cancelled by the trivial zeros of $\zeta(2s)$; the
integrand contains $\zeta(s)$, whose trivial zeros at $-2,-4,\dots$ do the
cancelling.

Item 6.15 is PK, (3.1.16) and the following discussion, pp. 84–85, which
cites Hardy (1920) for the conditions. PK describe them as holomorphy of
$\varphi$ in a sector $|\arg s|\le\alpha$, $\frac\pi2\le\alpha<\pi$, with
$|\varphi(s)|<Ae^{k|s|}$, $k<\pi$, and the strip $0<\mathrm{Re}\,s<a$; that
formulation does not ensure that $\varphi(-s)$ is defined on the strip.
The half-plane form stated here is Hardy's; it was not checked against
Hardy's text, which is not among the local sources. The counterexample
$\varphi(s)=\sin\pi s$ is PK, p. 85. Item 6.16 is BBMS, Theorem 6.98,
p. 193, and Corollary 6.100, p. 195, for the summation formula, and
Definition 8.1, p. 217, Lemma 12.2, p. 321, and Theorem 12.4, pp. 322–323,
for the sampling formula; in Corollary 6.100 the hypothesis is the absolute
convergence of $\sum_k\mathcal Mf(c+2\pi iTk)$, and in Theorem 12.4 the uniform
convergence on $\mathbb R_+$ is that of the series multiplied by $x^c$.

### 7. Mellin–Barnes integrals and asymptotics

Paris–Kaminski write Mellin–Barnes integrands with $z^{s}$ and gamma
functions $\Gamma(b-\beta s)$ (their (2.4.1)–(2.4.2)); items 7.9–7.11
use the convention $z^{-s}$ with $\Gamma(b+\beta s)$, obtained by
$s\mapsto-s$, so that the integrand is the Mellin transform. Item 7.1 is
PK, (2.1.8), p. 31, (4.1.14), p. 121, and §2.2.1, pp. 35–36, with the
parameters (2.2.2); the vertical-line form is also Bertrand–Bertrand–Ovarlez
in Poularikas, (12.27), p. 12-4. The ratio $\Gamma(z+a)/\Gamma(z+b)$ is
the case $p=q=1$ of §2.2.1, and PK, (2.1.16)–(2.1.17), p. 34, bound it.
Item 7.2 is PK, §2.4, (2.4.5)–(2.4.6) and Lemmas 2.4 and 2.5 (Rules 1 and
2), pp. 63–66; Marichev, §4, Theorem 18, p. 66, treats the same question.

Item 7.3 is PK, (3.3.2)–(3.3.3), p. 89, (3.3.9)–(3.3.10), p. 91, (3.3.31),
p. 96, and (3.3.34), pp. 96–97, the extension to $|\arg z|<\pi$ being stated
there by analytic continuation; Davies, §12.2, Examples 1–2, pp. 196–198,
gives the first two with ascending and descending residue expansions.
Item 7.4 is PK, (3.3.20) and (3.3.23)–(3.3.26), pp. 93–94, and Perron's
formula (3.3.29), p. 95, where the integral is to be read as the symmetric
limit. Items 7.5 and 7.6 are PK, Lemmas 3.5 and 3.6, pp. 103–106. In the
Parseval proof of Lemma 3.5, p. 104, the common strip is printed as
$\max\{-\mathrm{Re}\,a,-\mathrm{Re}\,b\}<\mathrm{Re}\,s<\max\{\mathrm{Re}\,c,
\mathrm{Re}\,d\}$; the upper bound must be $\min\{\mathrm{Re}\,c,
\mathrm{Re}\,d\}$.

Item 7.7 is PK, (3.4.8)–(3.4.9), pp. 110–112. Item 7.8 is PK, (3.4.4),
p. 108, the expansion on p. 109, (3.4.5), and (3.4.7) with the following
expansion, p. 110. PK say that the algebraic expansion of ${}_1F_1$
obtained from (3.4.4) holds in $|\arg z|<\frac\pi2$; since (3.4.4) is valid
for $|\arg(-z)|<\frac\pi2$ and ${}_1F_1(a;b;z)$ grows like $e^zz^{a-b}$ for
$\mathrm{Re}\,z>0$, the sector must be $|\arg(-z)|<\frac\pi2$, as stated here.

Item 7.9 follows Marichev, §4, (4.53), p. 70, and Theorem 18, pp. 66–67,
and BMS, §3.36, p. 533, which prints the residue sum and its range of
validity; the $G$-function form of $J_\nu$ is BMS, §3.10, p. 150. The
convergence conditions for the three contours are
the cases of PK's Rules 1 and 2 (item 7.2) with unit multiplicities. The
OCR of the local Marichev copy is poor, so it is cited for sections and
numbered formulas only. Item 7.10 is BMS, 3.36.1.1–3.36.1.2, p. 535, which
lists the balanced cases in full; Marichev, §1, the main theorem, p. 13,
is the evaluation method built on it. Item 7.11 is PK, §2.4, the footnote
to p. 63 and Rule 1, p. 66, and Marichev, §7, item 5 (Mellin–Barnes
integrals of a general form) and (7.68).

Item 7.12 is PK, (3.2.3)–(3.2.5) and Lemmas 3.3 and 3.4, pp. 86–88, after
Bleistein–Handelsman, and Bertrand–Bertrand–Ovarlez in Poularikas,
(12.155)–(12.158), p. 12-16. Item 7.13 is Oberhettinger, Introduction,
Theorems 1 and 2, pp. 7–9, after Doetsch, with the procedure of PK, §5.1,
pp. 179–180, and Poularikas, (12.165)–(12.167), pp. 12-16–12-17. Item 7.14
is Bertrand–Bertrand–Ovarlez in Poularikas, §12.2.2.6, pp. 12-16–12-17,
PK, (4.1.1)–(4.1.5), pp. 118–119, where the left side of (4.1.5) is
written from $n=0$ with $+\frac12f(0^+)$, equivalent to the form here, and
PK, (4.1.12), p. 120, for the theta example. Item 7.15 is
Davies, §13.4, pp. 218–219, Bertrand–Bertrand–Ovarlez in Poularikas,
§12.2.2.5, pp. 12-15–12-16, and PK, §5.1.1, (5.1.2), pp. 180–181, with the
convergent and asymptotic expansions of $e^zE_1(z)$; Davies derives
Watson's lemma by this route, and the growth hypothesis
$f(t)=O(e^{Ct})$ stated here is the classical one.

### 8. The Hilbert transform

King's two volumes use the kernel $1/(\pi(x-y))$ of this synopsis but the
Fourier transform $\int f(x)e^{-ix\omega}\,dx$; Grafakos uses the
normalization of the preamble and writes $\mathbb T^1=[0,1)$ with
$e^{2\pi imx}$, so his circle statements are rescaled here to period
$2\pi$. King's locators refer to Volume 1 unless stated.

Item 8.1 is Grafakos, Definition 5.1.1, (5.1.1) and (5.1.5), pp. 314–315,
and Remark 5.1.2, p. 315, with King, (1.2), p. 2, and the sign discussion
on p. 3. Item 8.2 is Grafakos, Theorem 5.1.12, p. 323, Example 5.1.11,
pp. 322–323, Remark 5.1.6, p. 319, and Corollary 5.3.6, p. 371 (the case
$p=1$); King, §3.4.1, pp. 96–99, gives Titchmarsh's proof for $L^1$.
Item 8.3 is Grafakos, (5.1.12)–(5.1.15), p. 317, together with King,
(4.172)–(4.176), p. 170, and the inversion property (4.18), p. 148.

Item 8.4 is Grafakos, Theorem 5.1.7 and (5.1.23), p. 320, Remark 5.1.8,
p. 322, and Exercise 5.1.12, p. 332, with the attribution to Pichorides
(and to Gohberg–Krupnik for powers of $2$) in the historical notes,
p. 416; King, (4.382)–(4.384), p. 203, states the same constant. Item 8.5
is Grafakos, Corollary 5.3.6, p. 371, (5.1.22), p. 319, Exercise 5.1.4,
pp. 330–331 (after Stein–Weiss), and the historical notes, p. 416, for
Kolmogorov's theorem and Davis's best constant. Item 8.6 is Grafakos,
Remark 5.1.9, p. 322, and King, §4.21, (4.428)–(4.431), pp. 211–212;
King's counterexample after Pitt is (4.432)–(4.435), p. 212. Item 8.7 is
Grafakos, (5.1.16)–(5.1.19) and Theorem 5.1.5, pp. 317–318, (5.1.31) and
(5.1.36), pp. 323–324, and Exercise 5.1.8, p. 331.

Item 8.8 is King, §4.22, (4.450)–(4.455), pp. 215–216. King's condition
(iv) on p. 215 requires only that $\int|F(x+iy)|^2dx$ be finite for each
$y>0$; this is too weak (the function $e^{-iz}/(z+i)$ satisfies it but its
boundary value has Fourier transform not vanishing on $\xi<0$). The proof
that follows in King, after Titchmarsh, uses the uniform bound, which is
the hypothesis stated here. Condition (iii) is King's "inverse Fourier
transform vanishes for $t<0$", restated in the preamble normalization.

Item 8.9 is King, §4.6, (4.64)–(4.75), pp. 155–156, and (4.82), p. 157,
King, §4.2, (4.4)–(4.6), p. 146, and Grafakos, Exercise 5.1.11, p. 332.
Item 8.10 is King, (4.111)–(4.113), pp. 160–161, and (4.157), p. 168.
Item 8.11 is King, §4.15, (4.257), p. 184 (Bedrosian), §4.16, (4.269)–
(4.270), p. 187 (Tricomi), and (4.350), p. 199. Cotlar's identity in item
8.4 is the case $f=g$ of Tricomi's identity. Item 8.12 is King, (2.227),
p. 59, restated as (4.19), p. 148.

Item 8.13 is King, §4.17, (4.328)–(4.344), pp. 195–197, and §4.18,
(4.352), p. 199; the projections are also Grafakos, (4.1.7)–(4.1.9),
p. 245, on the circle. King's (4.337) says the eigenvalue is
$-i\,\mathrm{sgn}\,n$ for $|n|\ge1$ and adds $H\phi_0=-i\phi_0$; the
statement for all $n$ follows because $\phi_n$ for $n\ge0$ has its only
pole at $-i$ and $\phi_n$ for $n<0$ only at $i$. The norm $\sqrt\pi$ is a
direct computation from $|\phi_n(x)|^2=(1+x^2)^{-1}$.

Item 8.14 is King, (3.285), p. 132, (6.78)–(6.82), pp. 302–303, and
(3.66)–(3.67), p. 94, for the kernel, together with Grafakos, Definition
4.1.5, p. 245, Proposition 4.1.6, p. 245, Theorem 4.1.7, p. 247, and the
historical notes, p. 416, for the norm of the conjugate function. King
notes on p. 302 that the conjugate series also appears with the opposite
sign in the literature.

Item 8.15 is King, (3.105)–(3.115), pp. 102–103, (1.6)–(1.7), p. 4, and
(5.88)–(5.90), p. 267, with Grafakos, Example 5.1.3, p. 315, and Exercise
5.1.3, p. 330. Item 8.16 is King, (4.148), p. 166, (5.29), p. 256, and
(5.33), p. 257, for the Gaussian; (9.78), p. 454, (9.106)–(9.108),
pp. 460–461, and (9.112), p. 461, for the Bessel and Struve functions;
(5.99)–(5.100), p. 269, for the one-sided exponential; and (5.111),
p. 271, for $\mathbf 1_{[0,\infty)}/(1+t)$. King writes $D(x)$ for Dawson's
integral; DLMF 7.2.5 writes $F(x)$.

### 9. The Stieltjes transform and the finite Hilbert transform

Zayed's chapter 8 is cited from page images, since its formulas do not
survive text extraction; the theorems it cites from Widder's *The Laplace
Transform* were not checked in Widder, whose copy is an image scan.
Tricomi's *Integral Equations* is likewise an image scan and is cited only
through King.

The definitions are Debnath–Bhatta, (9.7.3), p. 419, and (9.11.1), p. 429,
Zayed, Definitions 8.1–8.2, p. 175, and King, (11.2), p. 521. Item 9.1 is
Zayed, Theorem 8.1, p. 177, §8.3 and Theorem 8.3, p. 178, and (8.10),
p. 184. Item 9.2 is Debnath–Bhatta, (9.7.1)–(9.7.2), p. 419, Zayed,
(8.4), pp. 180–181, and Theorem 8.4, p. 181. Item 9.3 is King, (5.79)–
(5.82), pp. 265–266, and (5.105)–(5.106), p. 270, with Debnath–Bhatta,
Example 9.7.2, pp. 420–421, for the Mellin factorization of $Sf$.

Item 9.4 is Zayed, §8.2.2 and Theorem 8.2, p. 177. Item 9.5 is
Debnath–Bhatta, Theorem 9.7.1, p. 420, and Zayed, Theorem 8.5, p. 183.
Item 9.6 is Zayed, Theorem 8.6, (8.9), p. 183, and Debnath–Bhatta,
Theorem 9.9.1, p. 424; Zayed prints the range $k=1,2,\ldots$, but the
factor $(k-2)!$ requires $k\ge2$. Item 9.7 is Debnath–Bhatta,
(9.8.1)–(9.8.5), pp. 421–422, Theorem 9.8.1, p. 423, and (9.12.1)–
(9.12.4), p. 431. Debnath–Bhatta's (9.8.1), $S\{f(t+a)\}=\tilde f(z-a)$,
holds only when $f$ vanishes on $[0,a)$; the translation rule is restated
here for the shift to the right.

Item 9.8 is Zayed, Theorem 8.7 and its corollary, pp. 184–185, §8.7,
p. 184, and Theorem 8.8, p. 185. Item 9.9 is King, (8.7)–(8.16),
pp. 420–422, after Wong and McClure–Wong, and Debnath–Bhatta,
(9.10.2)–(9.10.3), p. 427; King does not state the order of the
remainder $R_n$ in (8.14), so the expansion is recorded as an asymptotic
series.

Item 9.10 is Debnath–Bhatta, Example 9.7.1, (9.7.7)–(9.7.8), p. 420,
Example 9.7.3, p. 421, and Exercise 2(a), p. 432, together with King,
(5.84)–(5.85), p. 266, and (5.97), p. 268. Debnath–Bhatta print
$\log|a/z|/(a-z)$ in (9.7.7), correct only for $z>0$, and omit the
condition $0<\mathrm{Re}\,\beta<1$ in (9.7.8). King's (5.85) and (5.97)
are stated for $z=x>0$ and continue analytically to the cut plane. Item
9.11 is Debnath–Bhatta, Example 9.11.1, (9.11.2)–(9.11.4), p. 430. Their
(9.11.4) gives $a^{\rho-1}e^{az}\Gamma(1-\rho)$, because the substitution
$t+z=u$ is made without moving the lower limit from $0$ to $z$; the
correct value carries the incomplete gamma function $\Gamma(1-\rho,az)$.

Item 9.12 is King, §11.1, pp. 521–522, (11.55)–(11.60), pp. 530–531, and
the Riesz bound quoted on p. 531; the value of $\mathcal T[1]$ is
Grafakos, Example 5.1.3, p. 315, with $[a,b]=[-1,1]$. Item 9.13 is King,
§11.12, (11.284)–(11.288), pp. 567–568, and §11.11, (11.262)–(11.269),
pp. 563–564, and (11.277), p. 566. King writes $Q_n(x)$ for the Ferrers
function on $(-1,1)$; the notation $\mathsf Q_n$ is DLMF's. Item 9.14 is
King, (11.51)–(11.52), pp. 529–530, with (4.269)–(4.270), p. 187, for
the hypotheses.

Item 9.15 is King, §11.4, (11.53)–(11.63), pp. 530–531, the function
classes on pp. 531–532 after Tricomi, and the alternative forms
(11.84)–(11.98), pp. 534–536; the compatibility condition is King's
(11.85)–(11.88), p. 535, which uses $1/p_1+1/p_2=1$ with
$(1-y^2)^{-1/2}\in L^{p_1}$, $p_1<2$, so that $f\in L^{p_2}$ with
$p_2>2$. The endpoint-boundedness of the two alternative forms is the
classical Kutta-condition reading used in King's thin-airfoil example,
§11.14, (11.361)–(11.363), p. 581; King does not state a Hölder
hypothesis, which is added here. The null-space statements are
consequences of the converse part with $g=0$.

Item 9.16 is King, (4.5)–(4.6), p. 146, combined with item 8.8, and
Davies, §7.4, pp. 121–123, for the imaginary-axis formula (7.24). Davies
states the Kramers–Kronig pair on p. 123 as
$K_r(\Omega)=-\frac1\pi\mathrm{p.v.}\int\frac{K_i(\omega)}{\omega-\Omega}
d\omega$, $K_i(\Omega)=\frac1\pi\mathrm{p.v.}\int\frac{K_r(\omega)}
{\omega-\Omega}d\omega$, for $K$ holomorphic in the upper half-plane.
Both signs are reversed: the indentation over the pole in his Figure 7.4
gives $\mathrm{p.v.}\int K(\omega)(\omega-\Omega)^{-1}d\omega=i\pi
K(\Omega)$, not $-i\pi K(\Omega)$. The causal response $K(\omega)=
i/(\omega+i)$, with $K_r=1/(1+\omega^2)$ and $K_i=\omega/(1+\omega^2)$,
satisfies the relations of item 9.16 and violates Davies's. His
imaginary-axis formula (7.24) is correct.

### 10. The Hankel transform

Sneddon defines the transform with the weight $x\,dx$, as here (§5-2,
p. 299), and so do Debnath–Bhatta, (7.2.8), p. 345, Davies, (14.1)–(14.2),
p. 227, and Piessens (Poularikas, Chapter 9, §9.2). Oberhettinger's tables
(Chapter I, p. 5) and Upadhyay–Maurya, (1.75), p. 24, use the symmetric
kernel $(xy)^{1/2}J_\nu(xy)$; their entries are converted here by the
relation in the introduction. Item 10.1 is Sneddon (5-2-8), p. 301, for the
bound, with the planar reduction in Debnath–Bhatta §7.2, pp. 344–345, and
Davies, pp. 229–230. Item 10.2 is Sneddon, Theorem 1, p. 309, Lebedev
(5.14.11), p. 130, and Upadhyay–Maurya, Theorem 1.21, p. 24, which cites
Watson, p. 456. Hankel's repeated integral is Debnath–Bhatta (7.2.11),
p. 345, and Piessens (9.10), p. 9-2. MacRobert's proof is Davies, p. 228.
Sneddon's Theorem 1 assumes only that $x^{1/2}f$ is piecewise continuous and
absolutely integrable, with $\nu>-\frac12$; pointwise convergence needs a
local bounded-variation (Dirichlet) condition as well, as in Lebedev and
Upadhyay–Maurya. Item 10.3 is Upadhyay–Maurya, Theorem 1.22, p. 24,
Sneddon, Theorem 2 and (5-6-1), p. 317, Debnath–Bhatta, Theorem 7.3.2,
p. 347 (formal), and Davies, p. 231. Item 10.4 is Upadhyay–Maurya,
Definition 1.9, p. 25, and the isometry of Theorem 1.22, p. 24, translated
from the symmetric kernel.

Item 10.5 is Sneddon (5-2-1) and (5-2-3), pp. 299–300, Debnath–Bhatta,
Theorems 7.3.1 and 7.3.3, pp. 347–348, Sneddon (5-4-2), p. 310, and Davies
§14.2, p. 230. Item 10.6 is Debnath–Bhatta, Theorem 7.3.4 and (7.3.10),
p. 349, Davies, p. 231, and Piessens (9.20), p. 9-3. Debnath–Bhatta assume
that $rf'$ and $rf$ vanish at both ends. For $0<|\nu|<1$ this does not
control the boundary term at $0$, so the boundary term is stated
explicitly here. Item 10.7 is Grafakos, Appendices B.4–B.5, p. 577, and the
ball example, p. 578. The planar case is also Debnath–Bhatta §7.2,
pp. 344–345, Davies, pp. 229–230, and Piessens §9.3, all with other Fourier
normalizations. Item 10.8 is Oberhettinger 5.1, 5.4 and 5.6, p. 45,
Sneddon (5-5-14)–(5-5-17), p. 315, and Debnath–Bhatta, Examples 7.2.1 and
7.2.2, p. 346. Oberhettinger 5.6 writes $P^{-\nu}_\mu$ for the function of
argument in $(0,1)$, which is the Ferrers function $\mathsf P^{-\nu}_\mu$ in DLMF
notation.

Item 10.9 is Oberhettinger 5.7, 5.9 and 5.13, pp. 45–46, Sneddon (5-5-19)
and (5-5-20), p. 316, and Debnath–Bhatta, Example 7.2.3, pp. 346–347.
Oberhettinger 5.13 states the general case with a Whittaker function
$M$; Kummer's transformation gives the ${}_1F_1$ form stated here. Sneddon's
(5-5-18), p. 316, is misprinted. It gives
$2\int_0^\infty f(2u^{1/2})J_\nu(2\xi u^{1/2})e^{-pu}\,du$, which does not match
the substitution used; the consistent form is
$\mathcal L[f(\sqrt{2x})J_\nu(\xi\sqrt{2x});p]$. The intermediate line that
follows is inconsistent in the same way, but the result (5-5-19) is
correct. Item 10.10 is Davies (14.8), p. 232, Grafakos, Appendix B.3,
p. 576, Sneddon (5-5-1) and (5-5-4), pp. 313–314, and Debnath–Bhatta,
Example 7.2.3, pp. 346–347. The Fourier transform of the ball is Grafakos,
p. 578. Sneddon derives (5-5-1) for $\mu>\nu\ge0$ (his parameters), which is
narrower than the range given here.

Item 10.11 is Oberhettinger 10.2–10.3, p. 80, Sneddon (5-5-2)–(5-5-3),
(5-5-9) and (5-5-10), p. 314, Davies (14.9), p. 232, and Debnath–Bhatta,
Example 7.2.2, p. 346. Item 10.12 is the classical Weber–Schafheitlin
formula. The sources read for this section give only its special cases:
item 10.11, Oberhettinger 10.5, p. 81 (in Legendre-function form), Sneddon
(5-6-2) and (5-6-3), p. 318, and Davies, p. 232. The general formula was
checked against these cases but is not located in a source read here, and
it needs a pointer, for instance to the DLMF. Item 10.13 is Sneddon
(5-5-13), p. 315, and (5-5-23), p. 317. Sneddon prints the range of (5-5-23)
as $-1-\nu<s<1+\nu$. The integral converges, conditionally, only for
$-1-\nu<s<\frac12$, and beyond that the formula holds only by analytic
continuation. Item 10.14 is Upadhyay–Maurya §4.2, (4.7)–(4.20), pp. 66–68,
rewritten with $\mu=\nu+\frac12$: their $j_\mu$ is $\mathfrak j_{\mu-1/2}$ here. The
convolution in the symmetric normalization is their Definition 1.8 and
Theorem 1.23, pp. 24–25.

Item 10.15 is Lebedev (5.14.1)–(5.14.7) and Theorem 3, pp. 128–129,
Sneddon (8-4-7)–(8-4-11), pp. 446–447, and Debnath–Bhatta, Theorem 13.2.1,
Definition 13.2.1, (13.2.7) and (13.3.1)–(13.3.5), pp. 502–504; see also
Piessens §9.6, p. 9-9. Sneddon's convergence statement asks only that
$f\in L^1(0,a)$, again with no local bounded-variation hypothesis.
Debnath–Bhatta (13.2.3) is garbled; it should read
$J_n'(ak_i)=J_{n-1}(ak_i)=-J_{n+1}(ak_i)$. In (13.3.3) and (13.3.5) the
boundary term is printed with $J_n(ak_i)$ or $J_1(ak_i)$, which vanish at the
zeros used, and should read $+ak_if(a)J_{n+1}(ak_i)$.

### 11. The Kontorovich–Lebedev transform

The normalization $\int_0^\infty f(x)K_{i\tau}(x)\,dx$ is Yakubovich (2.1),
p. 40. Sneddon (6-2-1), p. 359, and Davies (15.12), p. 257, use $dx/x$,
and Lebedev (5.14.14), p. 131, uses $x^{-1/2}$ on both sides. Oberhettinger,
Chapter V, (1)–(2), p. 241, puts the index variable in the forward
transform and $y^{-1}dy$ in the inverse. Item 11.1 is Yakubovich
(1.98)–(1.100), pp. 14–15, and (1.105)–(1.106), pp. 15–16; (1.106) was read
only in the text layer. Item 11.2 is Yakubovich, Lemmas 2.1–2.3 and (2.11),
pp. 40–42, with Sneddon (6-2-4), p. 359. Item 11.3 is Lebedev
(5.14.14)–(5.14.15), p. 131, and footnote 35, converted to the present
normalization by $\varphi=x^{-1/2}f$. Sneddon's theorem, (6-2-11), p. 361,
gives the same inversion under other hypotheses: in his normalization,
$x^{-1}f$ is continuously differentiable and $xf$ and $x(x^{-1}f)'$ are
integrable. Davies (15.12), p. 257, obtains the inversion formally. Item
11.4 is Yakubovich (2.14), Theorems 2.1–2.3 and (2.17), pp. 42–44. Item 11.5
is Yakubovich (2.43), Lemma 2.4, (2.48)–(2.49), Corollary 2.1 and Theorem
2.4 with (2.76), pp. 48–54, and Sneddon (6-4-1), p. 362.

Item 11.6 is Sneddon (6-1-29a)–(6-1-33), p. 358, Yakubovich (2.17), p. 43,
and the cylindrical-wave formula of Oberhettinger, p. 242, with
$\alpha=\pi-|\phi|$. Item 11.7 is Yakubovich (2.78), p. 54, and Sneddon
(6-1-34)–(6-1-35), p. 359. Item 11.8 is Yakubovich (2.125) and Theorem 2.7
with (2.127), p. 63. Item 11.9 combines Sneddon (6-1-34), p. 359, and
(6-4-2)–(6-4-3), p. 362, with Lebedev (5.14.16), p. 131, and the plane-wave
formula of Oberhettinger, p. 242. Oberhettinger prints the plane-wave
formula for $|\phi|\le\pi/2$; at $|\phi|=\pi/2$ it converges only
conditionally. Item 11.10 is Oberhettinger, Chapter V, entries 6–9,
p. 244, with entry 10 for the range condition. Item 11.11 is the
integration-by-parts rule used in Davies §15.5, p. 258; it is stated here
with its boundary condition. Item 11.12 is Yakubovich (6.1)–(6.6),
pp. 171–172, the pairs (6.74)–(6.77), p. 182, the Parseval relations
(6.81)–(6.83) and Theorem 6.5, pp. 183–184, and Theorem 6.8, p. 190.

### 12. The Mehler–Fock and other index transforms

The normalization of $\mathcal P$ is Sneddon (7-6-16)–(7-6-17), p. 392, and
Lebedev (8.9.2), p. 221. Sneddon (7-6-1)–(7-6-2), p. 390, is the
$\cosh\alpha$ form. Yakubovich (3.1), p. 75, defines
$\frac\pi2\int_0^\infty P_{-1/2+i\tau/2}(2y^2+1)f(y)\,dy$. His Theorem 3.9, p. 100,
uses the weight $\frac4{\pi^2}\tau\tanh(\pi\tau/2)$ and the space $L_{0,2}$, and it
becomes item 12.3 under $x=2y^2+1$ and $\tau\mapsto2\tau$. Item 12.1 is
Sneddon (7-4-1)–(7-4-5), p. 381. Item 12.2 is Lebedev (8.9.2)–(8.9.3) and
footnote 23, p. 221, with its integrability conditions as printed (the
exponent $-\frac34$ at $x=1$ is Lebedev's). The alternative condition is
Sneddon, Theorem 3, p. 390. Item 12.3 is Sneddon (7-7-1), p. 394 (formal),
Yakubovich, Theorems 3.8 and 3.9, pp. 96 and 100, and Yakubovich–Luchko,
Corollary 7.4, p. 136, with $a=\frac12$. Item 12.4 is Sneddon
(7-6-12)–(7-6-13), p. 391. The constant $\sqrt2/\pi$ follows from Sneddon
(7-4-3), p. 381. Item 12.5 is Yakubovich (3.2), p. 76, (1.101), p. 15, and
Theorem 3.4 with (3.87), p. 91. The displayed composition follows from
(3.2) by substitution and Fubini's theorem.

Item 12.6 is Sneddon (7-6-22) and (7-6-27), p. 392, and (7-6-3), (7-6-5),
(7-6-9) and (7-6-10), pp. 390–391. Sneddon writes $P_{-1/2+i\tau}(t)$ for
$|t|<1$; this is the Ferrers function. Sneddon's pairs for $(x+\cos\beta)^{-1/2}$ and
$\mathrm{sech}(\alpha/2)$ hold in the inverse direction; the forward integrals diverge
and are stated here as regularized limits. Item 12.7 is Sneddon (7-6-28),
p. 392, and the example following (7-7-1), p. 394. Item 12.8 is Sneddon
(7-13-1)–(7-13-7) and the Parseval relation, pp. 415–416. Sneddon remarks
there that the class of functions for which the inversion holds is not
clearly defined. The factor $w_m$ comes from the standard relation between
$P^{m}_\nu$ and $P^{-m}_\nu$, and it shows that Sneddon's weight
$(-1)^m\tau\tanh(\pi\tau)\Gamma(\frac12+m+i\tau)/\Gamma(\frac12-m+i\tau)$ is positive.
The generalized transform of complex order is Yakubovich–Luchko
(7.52)–(7.55), pp. 121–122, and, in Yakubovich's variables, Yakubovich
§3.3, (3.92)–(3.93) and Theorems 3.6–3.7, pp. 93–94.

Item 12.9 is Yakubovich–Luchko, Corollary 7.4 and (7.140)–(7.141), p. 136.
The corollary names the image space as $L_2(x^2(x+1)^{4a-3};\mathbb R_+)$. This
does not agree with the Parseval identity (7.141) and is probably a
misprint; the image space given here is the one that (7.141) requires. The
Jacobi-function form follows from the definition
$\phi^{(\alpha,\beta)}_\lambda(t)={}_2F_1(\frac{\alpha+\beta+1+i\lambda}2,
\frac{\alpha+\beta+1-i\lambda}2;\alpha+1;-\sinh^2t)$. Item 12.10 is Yakubovich
(1.101), p. 15, §7.1, (7.1)–(7.3), p. 200, Theorem 7.1 and (7.7), p. 201,
and Theorem 7.2 and (7.8), p. 202, together with the two-parameter
inversion (7.51) of Yakubovich–Luchko, p. 121. The factorization is written
with the Hankel transform of section 10 in place of Yakubovich's. The
parameter ranges of Theorem 7.2 are only partly legible in the copy at
hand, so its explicit inversion kernel is not reproduced. Item 12.11 is
Yakubovich–Luchko (7.50), p. 121; the companion Whittaker index transform
is Yakubovich (7.11), p. 203.

### 13. Abel integral equations and fractional integrals

Item 13.1 is Rubin, §2.1, (2.1.1)–(2.1.2) and Example 2.1, pp. 35–36, with
the half-line form (2.2.1), p. 40. Item 13.2 is Rubin, Lemma 2.2, p. 36,
definitions (2.1.5)–(2.1.10), Example 2.3 and Lemma 2.4, p. 37. Item 13.3 is
Debnath–Bhatta, §6.2, (6.2.1)–(6.2.8), p. 312; the abscissa condition is the
usual one for the convolution theorem and is not spelled out there. Item 13.4
is Rubin, (2.2.2), (2.2.3), Example 2.11, p. 40, Lemma 2.12 and the power
formula, p. 41, and the semigroup and integration-by-parts rules
(2.2.8)–(2.2.10), p. 42; the exponential and power examples are also
Debnath–Bhatta, (8.5.3)–(8.5.4), p. 382, and the semigroup law (8.5.7),
p. 382. Debnath–Bhatta, Definition 8.5.1, p. 381, calls (8.5.1) "the Mellin
transform of the Weyl fractional integral"; it is just the Weyl integral, and
its restriction $0<\mathrm{Re}\,\alpha<1$ is unnecessary.

Item 13.5 is Debnath–Bhatta, (8.5.13), p. 383, and (8.5.27)–(8.5.28),
p. 386, stated there "under suitable conditions"; the absolute-convergence
hypothesis given here is the one under which Fubini's theorem justifies the
computation. Item 13.6 is Rubin, §2.1.1, Theorem 2.5, p. 38, Theorem 2.7 and
Remark 2.8, p. 39. Item 13.7 is Rubin, Remark 2.9 and Proposition 2.10,
p. 39; the characterization follows from Proposition 2.10 together with
Theorem 2.5 (necessity because $I^{1-\alpha}_{a+}I^\alpha_{a+}f=I^1_{a+}f$).
Item 13.8 is Sneddon, §3-16, (3-16-6)–(3-16-8), pp. 208–209, Debnath–Bhatta,
§6.4, (6.4.1)–(6.4.4), p. 318, and Deans' chapter "Radon and Abel
Transforms" in Poularikas, Example 8.29, (8.109)–(8.110) and the Remark on
$g(+0)$, pp. 8-21–8-22. Sneddon's (3-16-6) assumes $g(0)=0$, which is
needed only for the second form.

Item 13.9 is Rubin, §2.6.1, (2.6.1)–(2.6.7), pp. 64–65, and §2.6.2,
(2.6.8)–(2.6.10), Lemma 2.42, p. 65; Rubin refers to Samko–Kilbas–Marichev
for $K^\alpha_\eta$. Sneddon, Problem 5-6, p. 345, defines the same
operators. Item 13.10 is Deans in Poularikas, §8.10.2, (8.118c), (8.119c),
(8.120c), pp. 8-23–8-24, §8.11.1, (8.126), (8.129)–(8.131) and (8.133),
pp. 8-27–8-28, and Example 8.33, p. 8-24; the inversion formula with its
hypothesis $f\in L^1(\mathbb R^2)$ is Rubin, Theorem 4.20, (4.3.14),
p. 136, with $n=2$. The Poularikas Gaussian (8.130) is
$\mathcal A[e^{-r^2}]=\sqrt\pi e^{-p^2}$, rescaled here. Deans, (3.7a,b),
p. 155, gives the same pair; Poularikas numbers four Abel transforms
$\mathcal A_1,\ldots,\mathcal A_4$, and $\mathcal A$ above is $\mathcal A_3$.
Item 13.11 is Rubin, Lemma 4.17, p. 135, and Theorem 4.20, p. 136. Item
13.12 is Deans in Poularikas, (8.127)–(8.128), p. 8-27, where the Fourier
normalization is already $e^{-2\pi ipq}$; Sneddon, §5-7, pp. 318–319, gives
the corresponding relations with Abel operators of a different
normalization.

### 14. The Radon transform

Locators in Helgason are to *Integral Geometry and Radon Transforms*
(2011); the 1999 *Radon Transform* has the same theorem numbering in
Chapter I. Helgason's dual transform uses the normalized measure on
$S^{n-1}$, so his $\check\varphi$ is $R^\#\varphi/|S^{n-1}|$, and his
Fourier kernel is $e^{-i\langle x,u\rangle}$; Natterer's Fourier transform
carries $(2\pi)^{-n/2}$, and Rubin's uses $e^{ix\cdot y}$ with the
normalized measure $d_*\theta$ in $R^*$. All constants above were converted
to the preamble normalization and to $R^\#$ with surface measure, and agree
with the sources after conversion.

Item 14.1 is Rubin, (4.1.2)–(4.1.11), pp. 121–124, Helgason, (1)–(2) and
Lemma 2.1, p. 3, and Lemma 2.3, p. 5, and Natterer, §II.1, p. 9 and the $L^1$
bound on p. 16. Item 14.2 is Rubin, Theorem 4.39 and Corollary 4.40, p. 151,
Helgason, (4)–(5), p. 4, and Natterer, Theorems 1.1, p. 11, and 1.2, p. 13.
Item 14.3 is Natterer, (1.7), p. 13, and Theorems 1.3 and 1.5, pp. 14–15,
and Rubin, Lemma 4.13, p. 133, and Proposition 4.37, p. 149, which gives
the $L^p$ range $1\le p<n/(n-1)$ in the form
$R^*Rf=2^{n-1}\pi^{n/2-1}\Gamma(n/2)I^{n-1}f$ with Rubin's normalizations;
the constant $|S^{n-2}|$ follows on multiplying by $|S^{n-1}|$, and the
form $2I^{n-1}$ from the Fourier transform of $|x|^{-1}$. Item 14.4
is Natterer, §II.2, Theorem 2.1, and Helgason, Theorem 3.1, p. 16, whose
constant $c=(4\pi)^{(n-1)/2}\Gamma(n/2)/\Gamma(1/2)$ becomes
$2(2\pi)^{n-1}$ for $R^\#$; Helgason requires $f(x)=O(|x|^{-N})$, $N>n-1$.
Items 14.5 and 14.6 are Natterer, (2.4)–(2.5) and remarks (2)–(3) after
Theorem 2.1, pp. 20–22, Helgason, Theorem 3.8, p. 22, and Rubin, §4.6.3,
p. 165. Helgason defines $H$ with the factor $i/\pi$ and Rubin
with $1/(\pi i)$, which accounts for the different signs; Deans' chapter in
Poularikas, (8.103)–(8.104), p. 8-21, gives the case $n=3$ in the preamble
normalization.

Item 14.7 is Helgason, Theorem 4.1, p. 25, with measure
$\frac12(2\pi)^{1-n}d\omega\,dp$ in his normalization, and Rubin, §4.6.4 and
Theorem 4.59, p. 166. Item 14.8 is Helgason, Lemma 2.3 and Theorem 2.4,
p. 5, and Theorem 2.10, p. 15, Natterer, Theorems 4.1 and 4.2, pp. 36–37,
and Rubin, Theorem 4.48, p. 154. Item 14.9 is Helgason, Theorem 2.6, p. 10,
Corollary 2.8, p. 14, and Remark 2.9, p. 15, and Natterer, Theorem 3.1,
p. 30, with the companion example after Theorem 3.2. Item 14.10 is
Helgason, Corollary 2.12, p. 16, Theorem 3.6, p. 20, and Theorem 5.5,
p. 30; Helgason's constant there is $c=(-4\pi)^{(n-1)/2}\Gamma(n/2)/\Gamma(1/2)$
with his $\Lambda$ and normalized dual.

Item 14.11 is Deans, §2.5, (5.1)–(5.3), pp. 61–62, which treats $e^{-|x|^2}$
(the scaling to $e^{-a|x|^2}$ is immediate), Rubin, (4.1.4), p. 122, and
Examples 4.18 and 4.19, pp. 135–136, and Deans in Poularikas, §8.7,
Example 8.28, (8.86), p. 8-18. Item 14.12 is Natterer, §II.1, pp. 9–10,
Theorem 1.1, p. 11, and Theorem 1.5, p. 15; note that $P^\#P$ has the kernel
$|x|^{1-n}$ whereas $R^\#R$ has $|x|^{-1}$. Item 14.13 is Rubin, (6.1.1)
and Theorem 6.1, pp. 279–280; Helgason, Theorem II.4.1, p. 77, gives an
explicit inversion of the Funk transform on even functions on $S^2$. Item
14.14 is Rubin, §4.12.3, Lemmas 4.127 and 4.128, pp. 231–233, Lemma 4.129,
p. 235, and Theorem 4.130, p. 237, with the boundedness in Example 4.36,
p. 149. For $\lambda=n/2$ it is the decomposition in Natterer, §IV.3,
pp. 95–101, which is not cleanly legible in the scanned copy. As a check,
$n=2$, $m=k=0$, $\lambda=1$ gives $s_\nu=2\sqrt\pi$.

### 15. The continuous wavelet transform

Debnath–Shah use $\hat f(\omega)=\int f(t)e^{-i\omega t}dt$; $C_\psi$ is
invariant under $\omega=2\pi\xi$, so 15.4 has the same constant in both
normalizations.

Item 15.1 is Debnath–Shah, Definition 3.2.1, p. 95, and Theorem 3.2.1,
p. 97; the sufficient condition (a finite first moment makes $\hat\psi$
Lipschitz at $0$) is an elementary complement. Item 15.2 is Debnath–Shah,
(3.2.8)–(3.2.10), p. 99. Item 15.3 is Debnath–Shah, Definition 3.2.2,
p. 100, the Fourier form on p. 103 and (3.2.22), p. 105, and Theorem 3.2.2,
p. 104; there the dilation rule is
stated for an operator $D_c$ whose normalization is not shown, so the
unitary dilation is used here. Items 15.4 and 15.5 are Debnath–Shah,
Theorems 3.2.3 and 3.2.4, pp. 104–105, and (3.2.26), p. 105, and Sheng's
chapter "Wavelet Transform" in Poularikas, (10.14), p. 10-6. The positive
scale form is the remark at the start of Debnath–Shah, §3.3, p. 106; the
symmetry condition on $|\hat\psi|^2$ needed there is implicit in the source.
Item 15.6 is Sheng in Poularikas, §10.2.1.5, (10.16)–(10.17), p. 10-7; the
range characterization follows because $C_\psi^{-1}W_\psi W_\psi^*$ is the
orthogonal projection onto the range.

Item 15.7 is Debnath–Shah, Example 3.2.1, (3.2.4)–(3.2.6), p. 96; the value
$C_\psi=2\log 2$ follows from (3.2.6) and
$\int_0^\infty\sin^4u\,u^{-3}du=\log2$. Item 15.8 is Debnath–Shah, Example
3.2.3, (3.2.11)–(3.2.12), p. 100; the value $C_\psi=2\pi$ is computed from
(3.2.12). Item 15.9 is Sheng in Poularikas, §10.2.5, p. 10-14, which notes
$H(0)\ne0$ for the Gabor–Morlet wavelet. Debnath–Shah, Example 3.5.1,
pp. 112–113, asserts that $e^{iat-t^2/2}$ satisfies the (fractional)
admissibility condition; for the angle $\pi/2$, where the fractional
Fourier transform is the Fourier transform, this is false, since the
transform does not vanish at $0$. The corrected Morlet function is
standard and verified directly.

Item 15.10 is Upadhyay–Maurya, (1.75), Theorems 1.21–1.22, Definition 1.8
with (1.79)–(1.80) and properties (i)–(iii) of $D_\mu$, pp. 24–25, and
Definition 1.9; the representation of $\psi(x,y)$ is the first step of the
proof of Theorem 2.1, p. 43. Property (ii), (1.83), prints the factor
$t^{-\mu-1/2}$ inside the $z$-integral; as printed it contradicts (iii),
(1.84), as $t\to0$, and fails for $\mu=\frac12$. Since $D_\mu(x,y,\cdot)$ is
the Hankel transform of $t^{-\mu-1/2}(xt)^{1/2}J_\mu(xt)(yt)^{1/2}J_\mu(yt)$,
the factor belongs on the right, as above. Item 15.11 is Upadhyay–Maurya, (2.9), p. 42,
and (2.10) with Theorem 2.1, p. 43, and Theorem 2.2, p. 44. Item 15.12 is
Upadhyay–Maurya, Theorems 2.3 and 2.4, pp. 44–46. The statement of
Theorem 2.3 prints the measure $db\,da/a^2$ and
$C_{\mu,\psi}=\int x^{-2\mu-2}h_\mu\psi(x)\,dx$ without the modulus squared;
its proof, the definition (2.9) and the inversion formula all use
$db\,da/a^{2\mu+2}$ and $|h_\mu\psi|^2$, which is what a direct computation
gives (the $a$-integral $\int_0^\infty|h_\mu\psi(ax)|^2a^{-2\mu-2}da$ equals
$x^{2\mu+1}C_{\mu,\psi}$ only for that weight). The two agree only for
$\mu=0$.

### 16. The Weinstein transform

Item 16.1 is Upadhyay–Sartaj, Definition 4.1, p. 29, (4.2)–(4.5), p. 30,
Lemma 4.1 and Theorem 4.1, p. 31. The source writes $n+1$ for $d$. Item 16.2
is (4.9)–(4.11), pp. 32–33. Item 16.3 is (4.15)–(4.16), p. 33, and
Proposition 4.1, p. 34; the source writes $\hat J_\alpha$. Item 16.4 is
(4.12)–(4.14), p. 33, and Proposition 4.2, p. 34. Item 16.5 is Definition
4.2, p. 34, Proposition 4.3, p. 35, and Proposition 4.4, p. 36; the
Riemann–Lebesgue statement is not in the source and follows from
Proposition 4.3, the density in Theorem 4.1 and the isomorphism of
Theorem 4.2. Item 16.6 is (4.18), p. 34, and Theorem 4.2, p. 37. Item 16.7
is the Example on pp. 34–35, which reads $(2t)^{-(\alpha+n/2+1)}$ with
$n=d-1$. Item 16.8 is Proposition 4.6, p. 37, and Theorem 4.3, p. 38. Item
16.9 is Proposition 4.5, p. 36.

Items 16.10 and 16.11 correspond to Definition 4.5, (4.30)–(4.33), and
Lemma 4.2, p. 39, Theorems 4.5 and 4.6, pp. 40–41, and Proposition 4.7,
p. 42. The source defines $\tau_x$ through a kernel $D_\alpha(x,y,z)$, (4.32),
given as an integral of three Weinstein kernels; in the $x'$ variables that
integral is a Dirac measure, not a function, so the definition is formal
there. The explicit form above (ordinary translation in $x'$, Bessel
generalized translation in $x_d$ via the classical product formula for
$\mathcal J_\alpha$) is the standard realization. With it the transform of
$\tau_x\varphi$ carries $e^{+ix'\cdot\xi'}$; the source's Lemma 4.2 prints
$e^{-ix'\cdot\xi'}$, which corresponds to translating by $-x'$. The
reflection $y'\mapsto-y'$ in 16.11 makes the convolution theorem hold
exactly with the kernel $\Lambda_\alpha$ of 16.4.

### Supplementary references

The two volumes of the Bateman *Tables of Integral Transforms*
(Erdélyi–Magnus–Oberhettinger–Tricomi), Gelfand–Vilenkin, Vol. 4, and
Gelfand–Graev–Vilenkin, Vol. 5, Tricomi's *Integral Equations* and
Widder's *The Laplace Transform* are present only as image scans, and the
copy of Natterer–Wübbeling has no readable text; none of them is cited by
locator above. Results that Zayed or Debnath–Bhatta attribute to Widder or
Tricomi are cited through those books. Titchmarsh's *Introduction to the
Theory of Fourier Integrals*, Watson's *Treatise on the Theory of Bessel
Functions*, Pandey and Gorenflo–Vessella have no local copy. The text
layers of Marichev's *Handbook*, Bochner–Chandrasekharan, Sneddon, Davies, Zayed and the
Poularikas handbook are partly garbled; their formulas were read from the
rendered pages where cited, and otherwise they are cited by section only.
Prudnikov–Brychkov–Marichev, Kuchment and Watanabe are not yet cited.
