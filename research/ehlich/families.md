# Growing an arithmetic solution while keeping its residues

In the [seven-group problem](arithmetic.md) call a tuple
$(r,u,v,a,b)$ admissible if $r>0$, $m=(r^2+3)/4\ge13$ is an integer
congruent to one modulo four, and

$$
4p=u^2+3v^2,\qquad 4d=a^2+7b^2,\qquad
16p=7r^2+9,\qquad 16d=11r^2+21.
$$

All five entries are integers. Subscript zero denotes a given tuple.

**Theorem.** Through every admissible tuple and for every positive
modulus $M$ there is an infinite sequence of admissible tuples with
strictly increasing orders $7m$, starting at the given one. All five
entries and the parameters $m,p,d,k,\lambda$ stay fixed modulo $M$.
One can also keep the constructed seven-by-seven table fixed modulo
$M$, using the same sign convention for $a$ as at the start.

In fact, **all polynomial identities** on the admissible tuples in
the specified residue class follow from the two norm equations.
In geometric terms those integral points are Zariski dense in the
threefold cut out by the equations.

Thus an arithmetic example such as 511 cannot be isolated by any
finite list of congruences on these data. The
[arithmetic theorem](arithmetic.md) gives rational Gram factors at
every step. The construction makes no assertion about sign matrices.

## 1. One conic moves both norms

The useful variable is a rational $t$ on the ellipse
$z_0^2+p_0t^2=d_0$. Keep $t$ fixed and vary $r,z$ subject to

$$
z^2+pt^2=d.
$$

Because $7p-3d=r^2$, the two identities

$$
p(7-3t^2)=r^2+3z^2,\qquad
d(7-3t^2)=t^2r^2+7z^2 \tag{1}
$$

hold together. The common extra factor cancels on dividing by the
initial norms. For example at 511 take

$$
(r_0,u_0,v_0,a_0,b_0)=(17,20,6,10,10),\qquad
t=5/13,\qquad z_0=175/13 .
$$

Indeed $175^2+127\cdot5^2=200\cdot13^2$.
With $w=26z$ the new equation is simply
$w^2-421r^2=831$, starting at $(w,r)=(350,17)$.

### Why an initial point always exists

Write $p,d,m,r$ for the initial parameters in this paragraph.
We have $4p=r^2+3m$ and $4d=r^2+7m$. Hence there are rational
$X,Y,U,V$ with

$$
m=X^2-pY^2=U^2-dV^2.
$$

In fact for $(c,j)=(p,3)$ or $(d,7)$ write $c=x^2+jy^2$ using the
given representation. For nonsquare $c$, the element
$y(r+2\sqrt c)/(x+\sqrt c)$ has norm $m$. For square $c$ use
$((m+1)/2)^2-c((m-1)/(2\sqrt c))^2=m$.

Set $A=(m+pY)/X$ and $B=(Y-1)/X$. Then

$$
d=p+m=A^2+pmB^2,\qquad
d(1+pV^2B^2)=A^2+pU^2B^2.
$$

Thus $(A+UB\sqrt{-p})/(1+VB\sqrt{-p})$ has norm $d$, giving the
required rational point on the ellipse.

### Choosing a nonsquare coefficient

We can choose a rational point with $z_0>0$ and
$11-7t^2$ positive and nonsquare. To see this, parametrize the
ellipse by lines through the point just obtained. The rational
points are dense in the real ellipse. Choose a rational parameter
in the open arc $z_0>0$, $11-7t^2>0$, then use parameters differing
from it by $1/s$. Write $t=P(s)/Q(s)$ with integer polynomials of
degree at most two and $Q$ of degree two.

The quartic $F=11Q^2-7P^2$ has positive leading coefficient and
simple zeros. Indeed $t=\pm\sqrt{11/7}$ cuts the ellipse in four
distinct points, all with $z_0^2=d_0-11p_0/7=3/7$. The line
parametrization is one-to-one there, and none is at $s=\infty$.

If $F(s)$ were a square for all large positive integers $s$, its
positive square root would eventually be an integer sequence with
third differences tending to zero, since it is a quadratic polynomial
plus $O(1/s)$ by expansion at infinity. The third differences would
then vanish eventually. This would make $F$ a polynomial square,
contradicting the simple zeros. A rational square which is an integer
is an integer square. This proves the choice.

## 2. A Pell step that preserves all the data

Write $t=h/l$ with $l>0$. Put $D=11l^2-7h^2$, $E=21l^2-9h^2$.
Both are positive and $D$ is nonsquare. The conic becomes

$$
y^2-Dr^2=E,\qquad y=4lz .
$$

The initial $y_0$ is an integer since it is rational with integral
square. The two new norm representations are given by

$$
\begin{aligned}
u+v\sqrt{-3}
 &= (u_0+v_0\sqrt{-3})\frac{r+z\sqrt{-3}}{r_0+z_0\sqrt{-3}},\\
a+b\sqrt{-7}
 &= (a_0+b_0\sqrt{-7})\frac{tr+z\sqrt{-7}}{tr_0+z_0\sqrt{-7}} .
\end{aligned}
$$

Taking norms and using (1) proves the equations. These are fixed
rational linear forms in $y,r$. Let $L$ clear their denominators.
Take a unit $\epsilon=c+e\sqrt D$ of norm one with positive integer
$c,e$. Some positive power $\delta$ of it is one modulo $16\cdot14ML$
in $\mathbb Z[\sqrt D]$, by finiteness of the group of units in the
quotient. Use

$$
y_i+r_i\sqrt D=(y_0+r_0\sqrt D)\delta^i,\qquad i\ge0 .
$$

The positive coefficients give strict growth. All four linear forms
stay integral and fixed modulo $14M$. The formulas for $m,p,d,k,\lambda$
give the same congruence, since $r_i-r_0$ is divisible by $16\cdot14M$.
The table uses $(2k-a)/7$ and a final division by two, so it is fixed
modulo $M$ as asserted. If the starting table uses $-a_0$, use $-a_i$
throughout in that formula.

For completeness, the unit used here follows from the pigeonhole
principle. There are infinitely many positive integer pairs $x,b$
with $|x-b\sqrt D|<1/b$, by comparing the fractional parts of
$j\sqrt D$ for $0\le j\le N$ in $N$ equal intervals and letting $N$
grow. Their nonzero integral norms $x^2-Db^2$ are bounded. Take two
with the same norm $f$ and the same coefficients modulo $|f|$.
The larger positive element divided by the smaller belongs to
$\mathbb Z[\sqrt D]$, by multiplication by the conjugate, and has
norm one. Being greater than one with positive reciprocal, it has
both coefficients positive.

## 3. Why the sequences fill out the algebraic variety

Fix a nonempty residue class as in the theorem. Start the construction
at **any** admissible point in it, regarding this point as the new
initial tuple. Suppose a polynomial $F(r,u,v,a,b)$ vanishes on all
admissible tuples in the class.

For each choice of $t,z_0$ in Section 1 with positive nonsquare
$11-7t^2$, the polynomial vanishes on the whole conic path given by
Section 2. Indeed substituting the four linear forms gives a polynomial
on $y^2-Dr^2=E$ with infinitely many zeros. Parametrizing by lines
through the initial point makes this a rational function of one
variable, which must vanish identically.

Differentiate the path with respect to $r$ at the initial point,
omitting the subscript zero there. From $z^2=d-pt^2$ we have

$$
r z'-z=-\frac{3(7-3t^2)}{16z}.
$$

Consequently the tangent vector, acting on polynomials, is

$$
T-\frac{3}{16pz}D_3-\frac{3t}{16dz}D_7,
$$

where

$$
\begin{aligned}
T&=\partial_r+\frac{p'}{2p}(u\partial_u+v\partial_v)
              +\frac{d'}{2d}(a\partial_a+b\partial_b),\\
D_3&=-3v\partial_u+u\partial_v,\qquad
D_7=-7b\partial_a+a\partial_b .
\end{aligned}
$$

For example, take the logarithmic derivative
$(1+z'\sqrt{-3})/(r+z\sqrt{-3})$ of the first varying factor.
The real coefficient is $p'/(2p)$ by (1), and the coefficient of
$\sqrt{-3}$ is $(rz'-z)/(r^2+3z^2)=-3/(16pz)$.
Using $tr+z\sqrt{-7}$ gives the second rotation term.

The pairs $(1/z,t/z)$ lie on $dX^2-pY^2=1$. There are infinitely
many by the quartic argument, so we can take three distinct ones.
They are noncollinear since a line meets this conic at most twice.
All three tangents annihilate $F$ at the given point. Thus $D_3F$
and $D_7F$ also vanish at that point.

This holds at every admissible point in the class, so the same
argument gives vanishing of every iterated derivative in $D_3,D_7$.
At each realized $r$ these two operators generate independent
rotations of the two real ellipses. In the coordinates
$(u,\sqrt3 v)$ and $(a,\sqrt7 b)$ they are constant multiples of
angular differentiation. The restriction of $F$ to the product of
the two ellipses is a trigonometric polynomial with all derivatives
zero at one point. It vanishes everywhere on that product.

Finally use the two norm equations to reduce $F$ to

$$
F_{00}+u F_{10}+a F_{01}+ua F_{11},
\qquad F_{ij}\in\mathbb R[r,v,b].
$$

At each realized $r$ the four signs of $u,a$ are available on an
open rectangle of $v,b$ on the real product. Thus all four
coefficients vanish as polynomials in $v,b$ there. Since Section 2
gives infinitely many distinct $r$, the four polynomials are zero.
This proves the identity assertion. It concerns only the five
arithmetic parameters and imposes no conclusion about binary lifts.
