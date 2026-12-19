# A volume-efficient placement of a welded quantum memory

## Statement and scope

There is an affirmative construction. We use **one copy**, with the original qubits and checks, of a three-layer welded code. Only the placement changes. Qubits that were far apart can become neighbors. All estimates below for perturbations and baths use distance in the **new** box.

More precisely, for all sufficiently large integer sides \(L\) there are \(\Theta(L^3)\) active spin halves on distinct sites, with a commuting Hamiltonian \(H_0\) of bounded degree, range and strength encoding exactly one qubit. Unoccupied sites can have dimension one. For any fixed interaction range and any sufficiently large **fixed finite** inverse temperature \(\beta\), there is a constant \(J_*>0\), independent of \(L\), such that for every Hermitian perturbation \(V=\sum_A V_A\) of this range with
\[
 J=\max_x\sum_{A\ni x}\|V_A\|\le J_*
\]
the following hold simultaneously for \(H=H_0+V\). Scalar terms can be dropped.

* The lowest two levels have separation \(O_p(L^{-p})\) for every \(p>0\), with gap at least \(1/2\) to the remaining spectrum.
* With near-equilibrium encoding, the decoded channel has vanishing diamond distance to the identity for \(0\le t\le\exp(cL^\alpha)\) for some \(c,\alpha>0\).

Here local detailed-balance dynamics means thermal Markov dynamics local in space, with bounded rates per site. We prove the second assertion for **all** Gibbs-stationary quantum Markov generators built from bounded-range local terms as specified in §6, even allowing exponentially or stretched-exponentially decaying tails, and give a primitive exact detailed-balance example at the perturbed Hamiltonian. We also cover the local symmetric KMS form in the posing work. Spatial locality of the actual dynamics matters. Fully secular energy projections with system-wide support do not qualify merely by originating from a local system-bath coupling. We require neither passive preparation nor a perturbation threshold uniform as \(\beta\) becomes unbounded.

## 1. Inputs and a growth estimate

Use Hayden, *Robust Passive Quantum Memory in Three Dimensions, Part I*, arXiv:2611.21749v1 [H], and the accompanying public formalization by the Passive Quantum Memory authors, repository `passive-quantum-memory` at commit `469790f90a50bb90cfce071cd5f0fd2e1e9beaf5` [F]. We specify the imported results precisely because the positive-temperature argument needs more than the witness statement printed in [H].

Take the active CSS code `bdlWeldedCode k`, after \(2k+2\) alternating half-steps, with \(\Lambda=54\cdot10^{23}\) and subdivision count \(m=4002\Lambda\). Use \(H_0=\sum_i Q_i\), \(Q_i=(I-S_i)/2\) for its Pauli checks \(S_i\), discarding identity rows. No pinned slots are included. Use the following facts.

1. Check weights are at most eight, qubit degrees at most four in each sector, with bounded original check incidence length and unit-ball multiplicity for each cell type at every level. There is one logical pair. See [H] §§2–3, [F] `Proofs/Step2DegreeAndWeld/DegreeOverlapAndDensityPreservation.lean` (including the half-step preservation lemmas), and `hasUniqueLogicalHomology_bdlWelded` in `Proofs/HierarchicalClusterDecoder/ClusterDecoderSynthesis.lean`. Each qubit meets both check types. Indeed the no-isolation invariant in `Proofs/Step1LLLDensity/NonIsolatedQubitsInvariant.lean` implies that meeting one implies meeting both, and a completely free qubit would contradict the next fact. Its one-site reduced ground state is maximally mixed by the two anticommuting local Pauli factors.
2. A Pauli of zero syndrome in an original max-norm ball of radius \(r\le\Lambda^{2k}\) is, up to phase, a product of checks centered within \(C(r+1)\) of the center. Apply `bdlWeldedCode_inf_cone_acyclicity` in [F] `Proofs/ConeAcyclicityRCA/RescaledRCASynthesis.lean` to its two binary parts. Compare [H] Thm. 3.9.
3. There are syndrome-corrected logical Pauli observables \(O_X,O_Z\) and two families of nonempty sets of checks, called witnesses. Each witness \(W\) is an **exact realizable syndrome**. Its size is at least \(w=w_k\ge(3/2)^k\). Each family contains at most \(B^h\) of size \(h\), with constant \(B\). A single Pauli flip can change a decoded sign only when the syndrome before or after contains a witness. The source is [F] `hasZeroSpilloverBallParityWitnessFamily_bdlWelded_lambdaPow` in `Proofs/HierarchicalClusterDecoder/ZeroSpilloverWitnessDecoder.lean`, with predicate `HasZeroSpilloverBallParityWitnessFamily` in `ZeroSpilloverBallParityHelpers.lean` and `three_div_two_pow_le_clusterRawWeight` in `ClusterDecoderSynthesis.lean` in that directory. Use only radius-zero discrepancies inside the theorem's balls. The ordinary witnesses of [H] Lemma 5.4 alone would not justify realizability.

For clarity on item 3, multiply each logical Pauli by the diagonal sign \((-1)^{\psi(s)}\) from its corresponding parity theorem, on the checks detecting the conjugate error. For instance \(O_X\) uses the primal parity on X-check syndromes of Z errors. Its sign change under a Z error increment is the parity difference plus the binary pairing of the increment with the logical X representative. This is precisely the difference tested by the theorem. Every syndrome that occurs comes from a Pauli, by the stabilizer decomposition or by extending independent stabilizers to a symplectic basis. The two observables commute with the checks, square to identity, anticommute, and restrict to the logical pair on the ground space. Set \(O_Y=i O_X O_Z\) with the usual Pauli convention. All realizable joint syndrome spaces have rank two and their labels form a binary linear space.

**Connectedness.** The graph on qubits joined by common checks is connected. The seed in [H] Lemma 2.3 has this property. In Def. 2.5 the edge qubits of a nonempty cylinder form a connected set under vertex X-checks. Each disk is connected by its radial tree with the innermost corner edges, and the rim bridges join layers. The qubits of each star are linked by the edge and tip-bridge Z-checks, since every coarse qubit has an incident Z-check. For each coarse incidence \((x,q)\) the star hub and cylinder meet the same rim X-check, and each coarse Z-check joins the incident stars at their tips via its copies. Hence all coarse paths lift to connections between stars, and all cylinder qubits join these stars. Empty check blocks add no qubits. The dual step gives the same conclusion. This rules out counting decoupled components.

**Uniform subcubic growth.** Write \(N=N_k\) for the number of qubits. We need the following local estimate in original coordinates, counting multiplicities, as well as a bound on \(N\).
\[
 \#\{q:\|\Phi(q)-x\|_{\max}\le r\}\le C(1+r)^{5/2}. \tag{1}
\]
Assign each fine cell to the coarse cell of its block in [H] Def. 2.5, including the dual construction. Its position differs from \(\Lambda\) times the parent position by at most \(C_0\Lambda\), by the bounded perturbation of the scaled vertices and convex interpolation in triangles of diameter \(O(\Lambda)\). Each parent has at most \(F=10^4m^2\) children, counting all types. Here is a loose count using [F] `Defs/Step2CylinderComplex.lean`. For a cylinder the link has at most eight qubit corners, 32 check corners and 32 arms, so at most \(72m\) subdivided link vertices. There are at most \(72m^2\) shell vertices, the same bound on radials, and \(32m^2\) shell segments. Count three times one apex plus vertices, radials and twice the segments, adding at most \(2(72+32)m\) bridge cells. For a star, count three times \(1+8m\) plus eight bridges. The remaining block has three cells. Zero rows may be kept in these counts. In particular \(F^2<\Lambda^5\).

Ascend \(j=\lceil\log_\Lambda(\max(1,r))\rceil\) steps or stop at the seed, whichever comes first. Unless stopped early, the ancestors lie in a ball of bounded radius by summing the rescaled displacements, so there are boundedly many by item 1. The seed has constant size. Each ancestor has at most \(F^j\) descendants, proving (1). Every qubit yields at least three star hubs in the next half-step, so \(N\) grows without bound. Each step has at most a constant times the previous qubit count in new qubits, since only nonempty checks generate cylinder edges and there are at most eight nonempty checks per qubit in aggregate. Thus \(N_{k+1}/N_k\) is bounded. Also \(N_k\le C F^{2k+2}\). Consequently both \(w\) and \(\Lambda^{2k}\) are at least positive powers of \(N\) for large \(k\).

## 2. Packing lemma

**Lemma.** Any \(N\) labelled points in three-space satisfying (1) admit a placement on distinct lattice sites in a cube of side at most \(C' N^{1/3}\) with new distances bounded by \(C'(1+\text{old distance})\). Constants depend only on the constant in (1).

**Proof.** Use max norms. We first obtain a uniformly Lipschitz map on the source space under which unit cubes contain boundedly many labels. Put
\[
 S_0=N^{1/3},\quad S_{i+1}=S_i^{19/20}.
\]
Starting with the constant zero map, add a displacement at each scale \(S=S_i\ge S_*\), where \(S_*\) is a sufficiently large absolute threshold for the given growth constant. At this step set
\[
 h=S^{9/10},\qquad R=S^{51/50},\qquad \delta=S^{-1/50}.
\]
Use a grid of half-open **source** cubes of side \(R\). At each grid vertex take three independent uniform variables on \([0,1]\), independently over vertices. For one coordinate let \(Y(x)\) be their trilinear interpolant and \(F_x\) the distribution function of \(Y(x)\). Take the displacement coordinate to be \(S(F_x(Y(x))-1/2)\). Use the same rule independently for all three coordinates.

At any fixed point the displacement is uniform on the cube of side \(S\) centered at zero. Indeed one of the eight weights is at least \(1/8\), giving a density bounded by eight, so the continuous probability integral transform applies. Moreover, deterministically \(Y\) is \(3/R\)-Lipschitz. Coupling by the same field gives \(\sup_t|F_x(t)-F_y(t)|\le 24\|x-y\|_{\max}/R\), by the density bound. The displacement therefore has Lipschitz constant at most \(48\delta\). Only vertices incident to occupied source cubes are needed. The sums of \(\delta\) and of \(S\) over steps are respectively bounded by a constant and \(2S_0\). In fact, towards coarser scales the \(\delta\)'s decrease by a factor at most \(S_*^{-1/950}\), and toward finer scales the \(S\)'s decrease by a factor at most \(S_*^{-1/20}\). Increase \(S_*\) so both factors are at most \(1/2\). All partial maps have a common Lipschitz constant.

Maintain after each step a bound \(A h^3\) on every aligned **target** grid cube of side \(h\). Start the first step with \(A=1\) as incoming constant. At later steps the previous mesh is \(g=S^{18/19}\), with bound \(A g^3\). For a fixed new target cube, only labels previously mapped into its enlargement by \(S/2\) on each side can contribute. Their count is at most \(A(S+h+2g)^3\) by covering with old grid cubes. At the first step just use \(N=S^3\). Each label enters with probability at most \(h^3/S^3\). Thus the expected count \(\mu\) is at most \(A h^3(1+C_1\delta)\) since \(g/S=S^{-1/19}\). Choose the outgoing constant \(A'=A(1+(C_1+1)\delta)\). These constants stay between one and a fixed bound by summability.

To make this simultaneous, color source cubes by parity in each coordinate. Within each of eight colors their contributions to that target cube are independent, since their vertex sets are disjoint. Each is in \([0,M]\), \(M=C_2 R^{5/2}\) by (1). For a color the variance sum is at most \(M\mu\). If the total exceeds \(A'h^3\), a color exceeds its own mean by at least \(u=A\delta h^3/8\). Bernstein's inequality and the union bound give probability at most
\[
 8\exp\!\left(-\frac{u^2}{2M(\mu+u/3)}\right)
 \le 8\exp(-c S^{11/100}),
\]
using \(27/10-2/50-51/20=11/100\).

Two target events sharing a vertex variable have contributing source points within \(2R\) of each other. By the deterministic Lipschitz bound on the previous map, the centers of the targets must be within \(C_3R\), allowing for both displacement cubes and the target mesh. Thus the dependency degree is \(O((1+R/h)^3)\), regardless of \(N\). There are only finitely many reachable targets. The symmetric Lovász local lemma applies after increasing \(S_*\), since the displayed probability times \(e\) times one plus the degree tends to zero. Fix a successful field and proceed.

The last mesh is bounded by \(S_*^{18/19}\) and at least one, hence even a translated unit cube meets only boundedly many labels. If there were no steps, \(N\) was already bounded. The image lies in a cube of side \(2S_0\). Round down, replace each unit grid cell by a fixed-size lattice block with enough sites for its multiplicity, and assign distinct sites inside it. This proves the lemma. \(\square\)

Apply the lemma only to the \(N_k\) genuine qubits. For any large \(L\), take the largest \(k\) with \(C'N_k^{1/3}\le L\), enlarging \(C'\) for integral rounding. The bounded ratio of consecutive counts gives \(N_k\ge c'L^3\). Each old check has bounded new diameter. We anchor it at any qubit in its support. Degree and strength are unchanged. This proves the density claim without using any added spins.

## 3. Local generation and decoder immunity after placement

There is a constant \(a>0\) such that for all large \(L\) the following estimates hold.

* Every zero-syndrome Pauli in a new ball of integer radius \(1\le r\le L^a\) is, up to phase, a product of checks supported in the concentric ball of radius \(D(1+r)^3\).
* Define a bad syndrome to be one with at least \(3|W|/4\) of the checks in some witness \(W\) violated. Let \(P\) project on all other syndromes. Then
\[
 [A,O]P=0,\qquad O\in\{O_X,O_Y,O_Z\}, \tag{2}
\]
for **every** operator \(A\) in such a ball.

For the first assertion partition the Pauli support into components by joining qubits sharing a check. No check touches two components, so each has zero syndrome separately. Each component has at most \((2r+1)^3\) sites and original diameter at most a constant times this number, by the old check range along a spanning tree. Apply §1 item 2 to each component in the original geometry, then use the placement lemma on the supporting qubits of the resulting checks. This proves the assertion whenever \(C(1+r)^3\le\Lambda^{2k}\). For (2), expand \(A\) in Paulis and implement each by single-site flips. At most \(8(2r+1)^3\) syndrome bits can have changed at any intermediate stage. Take \(a\) small enough that this is less than \(w/4\) and the preceding radius condition holds. This is possible since \(w,\Lambda^{2k}\) grow at least as positive powers of \(L\). Starting outside the bad set no intermediate syndrome contains a full witness. The parity property of §1 proves (2), including the product observable. Neither argument requires a locality bound for the inverse placement.

Write \(P_0\) for the ground projector of \(H_0\) and \(P_r(x)\) for the product of \(I-Q_i\) over checks supported in the larger ball of the first assertion, with \(D\) increased to include all checks meeting the smaller ball. For every \(A\) in the smaller ball,
\[
 P_r(x) A P_r(x)=c(A)P_r(x),\qquad P_0 A P_0=c(A)P_0. \tag{3}
\]
Indeed a nonzero syndrome kills both compressions, and a zero syndrome gives the same phase on both. Applying (3) to \(A^\dagger A\) gives \(\|A P_r(x)\|=\|A P_0\|\). On an arbitrary syndrome sector a zero-syndrome Pauli in the smaller ball has a scalar value determined just by the checks in the larger ball.

## 4. Stability of the lowest band

Here we give the modification needed for the cubic enlargement in (3). Simply quoting the linear-collar conclusion for the old embedding would leave a gap.

Group perturbations by an anchor in their support, writing \(V=\sum_x V_x\), \(\|V_x\|\le J\). Let \(H_s=H_0+sV\). On any initial interval with gap at least \(1/2\) above the bottom two states, there is a unitary \(U_s\) carrying \(P_0\) to this band, with
\[
 U_s^\dagger H_sU_s=H_0+\sum_x X_x(s),\qquad
 [P_0,X_x(s)]=0,\qquad
 \|X_x(s)\|\le C J,\quad
 \|X_x(s)-E_{x,r}X_x(s)\|\le J g(r). \tag{4}
\]
Here \(X_x\) is Hermitian, \(E_{x,r}\) is normalized partial trace onto the radius \(r\) ball with identities restored, and \(g\) is nonincreasing and decreases faster than any power, uniformly for \(J\le1\).

We detail the spectral-flow input to (4). Use the finite-volume Lieb–Robinson bound of Nachtergaele, Sims and Young, *Quasi-locality bounds for quantum lattice systems, Part I*, arXiv:1810.02428, Thm. 3.1 [NSY]. With transform \(\widehat f(\omega)=\int e^{it\omega}f(t)\,dt\), choose smooth real even \(\widehat f\) supported in \((-1/2,1/2)\), equal to one near zero. Put \(W(t)=\operatorname{sgn}(t)\int_{|t|}^{∞} f(u)\,du\) for \(t\ne0\), using the ordinary improper integral. Then \(W'=\delta_0-f\) and \(\widehat W=i(1-\widehat f)/\omega\) away from zero. Both time kernels have all absolute moments. With \(\tau_t^s A=e^{itH_s}A e^{-itH_s}\) put
\[
 D_s=\int W(t)\tau_t^s(V)\,dt,\qquad U'_s=iD_s U_s,\quad U_0=I.
\]
In an instantaneous eigenbasis, the matrix elements of \(iD_s\) from a low state \(b\) to an outside state \(a\) are \(V_{ab}/(E_b-E_a)\). Differentiating the spectral projection (or differentiating its commutation with \(H_s\) and its idempotence) thus gives \(P_s'=[iD_s,P_s]\). Also \(V+i[H_s,D_s]=\int f(t)\tau_t^s(V)\,dt\). Integrating the derivative of the rotated Hamiltonian yields (4) with
\[
 X_x(s)=\int_0^s U_u^\dagger\left(\int f(t)\tau_t^u(V_x)\,dt\right)U_u\,du .
\]
Each inner term has zero cross-band matrix elements by the frequency support.

For the uniform tail, the original flow here is generated by a bounded-strength finite-range interaction on a subset of the cubic lattice. The exponential Lieb–Robinson bound and averaging over unitaries on the complement give a truncation error for \(\tau_t^u(V_x)\) bounded by \(CJ\min(1,e^{v|t|-\mu r})\) with adjusted constants (sum the spatial exponential outside the ball). Splitting the integrals at \(|t|=\mu r/(2v)\) gives superpolynomial tails for each filtered site term. Decompose \(D_u\) into successive differences of ball truncations. For each \(p>3\), the sum of the norms of terms containing both \(y,z\) is bounded by \(C_p J(1+d(y,z))^{-p}\), since radius \(r\) must be at least \(d(y,z)/2\) and there are \(O((1+r)^3)\) possible centers. This power function is summable and has the convolution bound by splitting at half the distance. Applying [NSY] Thm. 3.1 to the \(u\)-flow over an interval of length at most one, first truncating the inner filtered observable to \(r/2\), costs at most \(C_p J(1+r)^{6-p}\) in addition to its truncation tail, by summing over the inner and outer sites. As \(p\) is arbitrary this proves (4).

Take \(K=\lfloor L^a\rfloor\). Suppress \(s,x\) and center \(X\) by subtracting \(c(E_{x,K}X)I\), calling the result \(Y\). By commutation in (4) and (3), \(\|Y P_0\|\le J g(K)\). Put
\[
 M_0=0,\qquad M_r=(I-P_r(x))E_{x,r}(Y)(I-P_r(x)),\quad 1\le r\le K .
\]
The norm equality following (3) implies \(\|(E_{x,r}Y)P_r(x)\|\le J(g(r)+g(K))\). Thus \(\|Y-M_r\|\le5Jg(r)\). Each \(M_r-M_{r-1}\) annihilates \(P_r(x)\) on both sides by nesting, and has norm \(\le J b(r)\) for superpolynomial \(b\), taking a fixed constant at \(r=1\). For any vector its absolute quadratic form is bounded by \(J b(r)\) times the expectation of \(I-P_r(x)\), itself at most the sum of checks \(Q_i\) used there. Each check is counted for at most \(C(1+r)^9\) centers. Since \(\sum_r(1+r)^9 b(r)<∞\), telescoping gives, in operator order with scalar shift \(E_s\),
\[
 -CJH_0-\epsilon I\le U_s^\dagger H_sU_s-H_0-E_sI
 \le CJH_0+\epsilon I,\qquad \epsilon=5L^3 Jg(K).
\]
Choose \(CJ\le1/4\). By min-max the band width is at most \(2\epsilon\) and the gap at least \(3/4-2\epsilon>1/2\) for all large \(L\), using the unperturbed unit lower gap. This strict improvement rules out a first crossing along the path. It proves the zero-temperature assertion.

## 5. Fixed-temperature estimate with the perturbation present

Let \(\Pi_s\) denote a realizable syndrome projector, \(E(s)=|s|\), and \(D_s^{\rm th}=\operatorname{Tr}(\Pi_s e^{-\beta H})\). We prove for all realizable \(s,s'\) that
\[
 \frac{D_s^{\rm th}}{D_{s'}^{\rm th}}\le
 3\exp\{-\beta(E(s)-E(s'))+|s\mathbin\triangle s'|\}. \tag{5}
\]
Here \(\beta\) is fixed and \(J\) sufficiently small depending on it and the range. In particular there is no error in the exponent proportional to the volume. We give the argument since the interactions in the packed box are new.

**Expansion on connected sets.** Make a graph on the anchors of \(V_x\). Join anchors whose fixed support balls intersect or touch a common check, where touching means intersecting its support. The maximum degree \(\Delta\) is bounded. Incompatible sets intersect or have an edge between them. Write \(N[G]\) for the closed graph neighborhood and \(d_0=1+\Delta\). There are at most \(C_4^n\) connected sets of size \(n\) containing a given anchor, by walks traversing a spanning tree twice.

Expand \(e^{\beta H_0}e^{-\beta H}\) as a time-ordered Dyson series with letters \(-e^{tH_0}V_xe^{-tH_0}\) on \(0\le t\le\beta\). Each \(V_x\) has a Pauli expansion with sum of absolute coefficients at most \(C_5J\), by bounded support. Each Pauli shifts the syndrome deterministically, touching at most \(q_0\) checks. At a given syndrome the conjugated letter for this Pauli therefore has additional multiplier of absolute value at most \(e^{\beta q_0}\), depending only on touched check bits.

For a nonempty connected set \(G\) define \(A_s(G)\) on the rank-two sector by summing the compressed Dyson terms whose **set** of used anchors is exactly \(G\). With \(n=|G|\),
\[
 \|A_s(G)\|\le t_*^n,\qquad t_*=\exp(\beta C_5 J e^{\beta q_0})-1 .
\]
Indeed for multiplicities \(n_x\ge1\) the time simplex and the number of orders give \(\prod_x\beta^{n_x}/n_x!\). This bound also justifies absolute rearrangement in every finite volume. The activity is Hermitian by inclusion-exclusion over subsets \(T\subseteq G\) of the Hermitian compressions \(e^{\beta E(s)}\Pi_s e^{-\beta(H_0+\sum_{x\in T}V_x)}\Pi_s\).

There is the exact identity on the syndrome space
\[
 e^{\beta E(s)}\Pi_s e^{-\beta H}\Pi_s
   =\sum_{\mathcal G}\ \prod_{G\in\mathcal G} A_s(G), \tag{6}
\]
with the empty product identity and the sum over unordered compatible collections. In fact, partition the used anchors into connected components. Distinct components have disjoint touched check sets, hence returning to \(s\) forces each component to have net zero shift. Their Pauli actions commute and their multipliers are independent of the other components' shifts. All interleavings partition the product of the individual time simplices up to null boundaries. This proves the factorization even though \(\Pi_s\) itself need not factor.

Fix \(T=\lfloor c_0 L^a\rfloor\) for small constant \(c_0>0\). For \(n\le T\) the whole Pauli product lies in a ball of radius \(C_6 n\le L^a\) at each anchor in \(G\). In surviving terms it has zero syndrome. By §3 the activity is then a real scalar \(z_s(G)\) times identity. It depends only on syndrome bits of checks anchored within \(C_7(1+n)^3\) of that anchor, including all touched checks. The choice of a local generating product can be fixed independently of \(s\).

**Scalar estimate.** For any anchor subset \(U\) let \(Z(U)\) be the compatible sum over sets of size \(\le T\) in \(U\), for arbitrary real activities \(|z(G)|\le t_*^{|G|}\). We claim \(Z(U)>0\) and \(Z(U\setminus D)/Z(U)\le2^{|D|}\). Induct on \(|U|\), starting from \(Z(\varnothing)=1\). At \(x\in U\),
\[
 Z(U)=Z(U\setminus\{x\})+
   \sum_{G\subseteq U,\ x\in G}z(G)Z(U\setminus N[G])
\]
where here and below activities are indexed only by allowed connected sets. By induction the absolute correction divided by \(Z(U\setminus\{x\})\) is at most
\(\sum_{n\ge1}(C_4 t_* 2^{d_0})^n\le1/2\)
for small \(J\). This proves the one-site claim and iteration proves the general one.

Write \(Z_s\) for the scalar sum on all anchors at \(z_s\). Interpolate linearly from \(z_s\) to \(z_{s'}\). The logarithmic derivative with respect to each activity is \(Z(U\setminus N[G])/Z(U)\le2^{d_0 n}\). For a given differing check, at most \(C_8(1+n)^9 C_4^n\) sets of size \(n\) can detect it by the preceding support bound and the lattice volume. Since the activity difference is at most \(2t_*^n\),
\[
 |\log Z_s-\log Z_{s'}|
 \le |s\mathbin\triangle s'|
 \sum_{n\ge1} 2C_8(1+n)^9(C_4 t_*2^{d_0})^n
 \le |s\mathbin\triangle s'|
\]
after reducing \(J_*\).

For the remaining terms in (6), first fix all components of size \(>T\). The smaller ones sum to the scalar partition function excluding the closed neighborhoods of the large ones. Divide by \(Z_s\) and use the deletion bound. Summing norms over nonempty collections of large components gives a relative error at most
\[
 \exp\!\left(L^3\sum_{n>T}(C_4t_*2^{d_0})^n\right)-1\le 1/2
\]
for large \(L\), by dropping compatibility in the nonnegative majorant and using \(1+x\le e^x\). Thus the normalized left side of (6) divided by \(Z_s\) lies between \(I/2\) and \(3I/2\). Taking traces proves (5).

**Erasure.** For a fixed witness \(W\), on the event \(|s\cap W|\ge3|W|/4\) the injective map \(s\mapsto s'=s\mathbin\triangle W\) stays in the realizable space by §1 item 3. The energy drop is \(2|s\cap W|-|W|\ge |W|/2\). Summing (5) over this event, then over witnesses, for \(\rho=e^{-\beta H}/\operatorname{Tr}e^{-\beta H}\) we obtain
\[
 p_{\rm bad}=\operatorname{Tr}\rho(I-P)
 \le 6\sum_{h\ge w}\left(B e^{1-\beta/2}\right)^h\le C e^{-c w}. \tag{7}
\]
Take \(\beta>2(1+\log B)\). The smallness conditions hold for a common positive \(J_*\) at this \(\beta\), also satisfying §4. All estimates apply to the actual perturbed Gibbs state. No commutation of \(\rho\) with \(P\) was assumed.

## 6. From rarity to a quantum channel

We give the explicit dynamics and readout conventions. Write \(\|A\|_\rho=\|A\sqrt{\rho}\|_{\rm HS}\). Let \(\mathcal T_t=e^{t\mathcal L}\) be a unital completely positive Heisenberg semigroup preserving \(\rho\), with local generator, including Hamiltonian evolution. For bounded-range terms take any sum of maps on fixed-radius balls (tensor identity on the complement) with bounded sum of induced operator norms per center. It is enough that there are radius-\(r\) truncations of this form with total norm budget \(C L^3\) and error in induced norm \(\le C L^3 e^{-c r^\nu}\) for some \(\nu>0\). This includes bounded-rate local Lindblad jumps and local Hamiltonian terms with such tails. For instance a jump \(J_b\) with rate \(\gamma_b\) costs at most \(2\gamma_b\|J_b\|^2\). Fixed-range maps from finitely many types of local channels also meet this condition. Gibbs detailed balance implies stationarity. We do not need reversibility here.

Each local map \(F\) may be centered by subtracting \(F(I)\,\cdot\), doubling the norm budget at most and at most doubling the truncation error since \(\mathcal L(I)=0\). A centered map supported in a ball where (2) holds satisfies \(F(O)P=0\). Indeed write it as \(\sum_j A_j(\cdot)B_j\) with local matrices, possible by matrix units. Then \(F(O)P=\sum_j A_jB_j OP=0\) by (2). This exact cancellation requires no norm bound on the matrix-unit expansion. With \(r=K\), (7) yields
\[
 \|\mathcal L(O)\|_\rho
 \le C L^3\left(\sqrt{p_{\rm bad}}+e^{-c K^\nu}\right)=:\epsilon_L.
\]
By Kadison–Schwarz and stationarity \(\mathcal T_t\) contracts this norm. Integrating \(\mathcal T_u\mathcal L(O)\) gives
\[
 \|\mathcal T_t(O)-O\|_\rho\le t\epsilon_L. \tag{8}
\]
The same estimate for \([H,O]\) alone has no truncation tail. In particular
\[
 \|[\sqrt\rho,O]\|_{\rm HS}\le(\beta/\sqrt 2)\|[H,O]\|_\rho=:\delta_O. \tag{9}
\]
In the energy basis this follows by bounding the squared difference of square-root Gibbs probabilities by \((\beta^2/4)(E_i-E_j)^2(p_i+p_j)\) and using Hermiticity. Write \(\delta=\max_O\delta_O\).

The exact anticommuting involutions identify the Hilbert space with \(\mathbb C^2\otimes\mathcal K\) so that the observables are the usual Pauli matrices on the first factor (identify the two Z eigenspaces by X). Decode by tracing out \(\mathcal K\). The Pauli twirl is
\(\bar\rho=I_2/2\otimes\sigma\), \(\sigma=\operatorname{Tr}_{\mathbb C^2}\rho\). By (9) and Schatten Cauchy–Schwarz, \(\|\bar\rho-\rho\|_1\le 2\delta\). Encode the input \(\xi\) as \(\xi\otimes\sigma\) in this decomposition. This channel decodes exactly at time zero and has the equilibrium auxiliary state. Its maximally mixed input produces a state stretched-exponentially close to equilibrium. The input states are dominated by \(2\bar\rho\).

In fact every encoded input is locally near equilibrium. For a nonidentity logical Pauli \(B\), choose another \(C\) anticommuting with it. By invariance of the twirl,
\[
 2\operatorname{Tr}(A B\bar\rho)=\operatorname{Tr}((A-CAC)B\bar\rho).
\]
For \(A\) in a radius-\(K\) ball the operator on the right before \(\bar\rho\) annihilates \(P\) by (2), since \(P\) commutes with \(B,C\). Cauchy–Schwarz bounds the right side by \(2\|A\|\sqrt{p_{\rm bad}}\) as \(\operatorname{Tr}((I-P)\bar\rho)=p_{\rm bad}\). By the Bloch expansion and duality each such reduced input differs from the Gibbs reduction by at most \(2\delta+3\sqrt{p_{\rm bad}}\) in trace norm.

To see recovery explicitly, extend the encoding linearly to each input Pauli \(P_b\), including identity. Its output \(2O_b\bar\rho\) differs from \(2O_b\rho\) by at most \(4\delta\) in trace norm. For \(D=\mathcal T_t(O)-O\), \(\|D\|\le2\) and \(|\operatorname{Tr}D O_b\rho|\le\|D\|_\rho\) by Hermiticity and Cauchy–Schwarz. Thus every Pauli matrix element of the channel error is \(O(t\epsilon_L+\delta)\). This controls diamond norm by a universal constant times the same quantity. Indeed decompose any trace-norm-one joint input into \(\frac12\sum_b P_b\otimes R_b\), where \(\|R_b\|_1\le1\) by duality, and expand each output in the same Pauli basis. Since \(w,K\) are at least powers of \(L\), this proves the claimed time scale. The decoder is a fixed final readout with no intermediate operations.

**Local KMS forms.** The conclusion also has the autocorrelation interpretation of [H] Eq. (58). Let \((A,B)_s=\operatorname{Tr}\sqrt\rho A^\dagger\sqrt\rho B\), and suppose the dissipative part has the Dirichlet form
\[
 \mathcal E(A,A)=\tfrac12\sum_j\gamma_j\|[J_j,A]\|_s^2,\qquad
 \sum_j\gamma_j\|J_j\|^2=O(L^3)
\]
with bounded-range jumps and coherent part \(i[H,\cdot]\). By (2) applied also to adjoints and \(\sqrt{p_i p_j}\le(p_i+p_j)/2\), \(\mathcal E(O,O)\le C L^3 p_{\rm bad}\). The evolution contracts the symmetric norm. For \(D=\mathcal T_t(O)-O\), differentiating \(\|D\|_s^2/2\), the coherent part is bounded by \(2\|[H,O]\|_s\) and the dissipative part by \(-\mathcal E(D,D)+\sqrt{\mathcal E(D,D)\mathcal E(O,O)}\le\mathcal E(O,O)/4\). Thus \(\|D\|_s^2\le C t L^3\sqrt{p_{\rm bad}}\). For physical unital completely positive dynamics the same readout proof works, using
\[
 |\operatorname{Tr}D O_b\rho|\le |(D,O_b)_s|+2\delta\le\|D\|_s+2\delta
\]
by (9). An abstract form lacking complete positivity is only an autocorrelation estimate.

## 7. An actual thermal bath for generic perturbations

For completeness here is a primitive, exponentially local, KMS detailed-balance realization within §6. We include the construction to avoid assuming the existence of strictly finite-support energy eigenoperators for a generic interacting Hamiltonian.

Use each single-site Hermitian Pauli \(A\) and put \(D=\sqrt\rho\),
\[
 J_A=e^{-\beta H/4} A e^{\beta H/4},\quad B_A=J_A^\dagger J_A,\qquad
 (G_A)_{ij}=\frac i2\tanh\!\left(\frac{\beta(E_i-E_j)}4\right)(B_A)_{ij}.
\]
Set \(Z_A=-B_A/2-iG_A\). The map \(F_A(X)=J_A^\dagger X J_A+Z_A^\dagger X+X Z_A\) is a unital-generator Lindblad term since \(G_A\) is Hermitian. The identities \(J_A D=D J_A^\dagger\) and \(Z_A D=D Z_A^\dagger\) give self-adjointness of \(F_A\) for \((\cdot,\cdot)_s\) by cycling the trace. Hence the sum preserves \(\rho\) and satisfies KMS detailed balance. Add \(i[H,\cdot]\) for the coherent motion. If an observable \(X\) has purely imaginary eigenvalue for the full generator, take the stationary expectation of
\[
 \mathcal L(X^\dagger X)-\mathcal L(X^\dagger)X-X^\dagger\mathcal L(X)
     =\sum_A [J_A,X]^\dagger[J_A,X].
\]
The result is zero, so faithfulness gives commutation with every \(J_A\). By common similarity these generate the full matrix algebra. Thus \(X\) is scalar. Contractivity excludes peripheral Jordan blocks and proves primitivity in finite volume.

We check size-independent bounds on the terms and their spatial tails. Let \(u=\beta/4\). For \(0\le t\le u\), the observable \(e^{tH_0}e^{-tH}Ae^{tH}e^{-tH_0}\) solves the commutator equation with generator \(-e^{tH_0}V e^{-tH_0}\). Each conjugated term has fixed enlarged support and norm \(\le C_\beta J\), since only checks touching the original support matter and they commute. Expand in time-ordered nested commutators. At order \(n\) the next support must meet the existing union, of cardinality at most \(1+bn\) and radius at most \(b(n+1)\), where \(b\) is constant. There are at most \(C(1+bn)\) choices for that anchor. Thus the sum of norms at order \(n\) is at most \((C'_\beta J)^n\), since the product of choice bounds is at most \(C''{}^n n!\) and the integration volume is \(u^n/n!\). Conjugating back by \(e^{-uH_0}\) enlarges each support by a constant radius and costs at most \(e^{C_\beta(1+n)}\), by the same commuting-check argument. Decrease the constant \(J_*\) once more to make this a geometric tail. This proves bounded norm and exponential approximation in balls for \(J_A\) and hence \(B_A\).

For \(G_A\), the scalar identity
\[
 \tanh(\beta\omega/4)=\frac4\beta\int_0^{∞}\frac{\sin(t\omega)}{\sinh(2\pi t/\beta)}\,dt
\]
follows by expanding the reciprocal hyperbolic sine into odd exponentials and using the logarithmic derivative of the Euler product for \(\cosh\). Thus use the difference of the forward and backward real-time evolutions of \(B_A\), divided by \(2i\), in this integral. Its norm is \(\le\min(\|B_A\|,t\|[H,B_A]\|)\) for \(t>0\), with the commutator uniformly bounded by summing the exponential ball decomposition times \(C(1+r)^3\). For radius \(r\) and \(0<t\le c_1r\), first approximate \(B_A\) on radius \(r/2\), then apply the exponential Lieb–Robinson estimate of §4 with \(c_1\) sufficiently small. The error after projection to radius \(r\) is bounded by \(C e^{-c_2 r}\) and also by \(Ct\). Using the geometric mean makes the kernel integrable at zero with exponential spatial decay. For larger times the kernel itself gives an exponential tail. This proves the asserted locality of \(G_A\), hence of \(F_A\), including uniformly bounded rates. Truncating the operators in the generator gives exactly the norm budgets of §6.

All constants can therefore be chosen simultaneously at each fixed sufficiently low positive temperature and fixed perturbation range. The construction concerns asymptotic existence. Its constants are large, and neither a favorable threshold nor an efficient placement algorithm is needed for the result.

## 8. Compatibility of the readouts

At zero temperature the logical space is transported by \(U_1\) of §4. One can in fact use a common final decoding channel. Measure the perturbed lowest-band projector \(P_*\) at readout. On success apply \(U_1^\dagger\) and decode the original logical qubit, on failure use the decoder of §6. This is exact on the transported band and entails no operations during storage. The relative phase there under isolated evolution is bounded in magnitude by time times the band width, up to the choice of a common phase.

Here is why the extra measurement does not spoil the positive-temperature conclusion. Greedily choose at least \(c_3N\) qubits with disjoint incident check sets, using the bounded degree and weight. Pick a single flip of nonzero syndrome on each. Subsets give distinct syndromes with energy at most eight times the subset size. Thus \(\operatorname{Tr}e^{-\beta H_0}\ge2(1+e^{-8\beta})^{c_3N}\). By eigenvalue perturbation, \(\|V\|\le NJ\) on the active spins and
\[
 \operatorname{Tr}(P_*\rho)\le
 e^{2\beta NJ}(1+e^{-8\beta})^{-c_3N}.
\]
Reduce \(J_*\) at the fixed \(\beta\) so this is exponentially small in \(N\). The evolved physical marginal for any input, including one with reference, is bounded above by twice the evolution of \(\bar\rho\). The latter stays within \(2\delta\) in trace norm of \(\rho\), by stationarity and contractivity. Thus the success probability \(p\) is stretched-exponentially small uniformly in time. Dropping the off-diagonal blocks costs at most \(2\sqrt p\) in trace norm by factoring the joint state through its square root and using Cauchy–Schwarz. Changing the output on the success block costs at most \(2p\). This gives the same lifetime conclusion with the common decoder. It does not claim passive cooling from the hot state or convergence from the ground band to the specified near-equilibrium preparation.

