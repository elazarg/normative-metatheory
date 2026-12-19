# 1. Systems and their origins

[Reading guide](README.md) · [Proof guide](../Normative/README.md) · [Next chapter](cases.md)

A secretary signs a letter promising transport to a visiting team. Whether the signature binds the club depends on the secretary's authority. If the signature binds the club, the duty to provide transport may survive the secretary's departure from office.

Two standards are at work here. One confers a power and the other imposes a duty. The power must be in force when the secretary acts. Once the duty has arisen, its duration depends on the rules governing discharge and release. We therefore need a way to record both the standards that apply at a given time and the events through which they can change.

## A frame and four observations

A **frame** specifies a set $S$ of situations, a set of actors and a set $X_a$ of acts for each actor $a$. It also specifies the possible occurrences. We write $s\xrightarrow e t$ when an event labelled $e$ can take the system from situation $s$ to situation $t$. Equivalently, $t$ belongs to the set $U(s,e)$ of possible successors. A situation may include a whole history. An event label may record who did what, in which office and to whom.

Let $N$ be a set of standards. Distinct standards may have the same content. A contract and a standing rule of the club may each require the same delivery. Releasing the club from the contract could leave the standing rule in force.

A **system** $k$ on this frame specifies four observations. We omit the index $k$ when only one system is under consideration.

| Observation | Type | Meaning |
|---|---|---|
| Standards in force | $V(s)\subseteq N$ | The standards that apply at $s$, including any grants of power |
| Value | $R(s,a)$ a preorder on $X_a$ | $xRy$ means $x$ is at least as good as $y$ |
| Guidance | $C(s,a,\mathcal X)\subseteq\mathcal X\subseteq X_a$ | Permissible choices from the menu $\mathcal X$ |
| Recognition | $T(s,e)\subseteq U(s,e)$ | Successors at which this occurrence counts |

**Inertia** requires the same standards to be in force before and after a rejected transition. For $t\in U(s,e)$,

$$
t\notin T(s,e)\quad\Longrightarrow\quad V(t)=V(s).
$$

Inertia is a one-way implication. An event that changes the standards in force must be recognized. A recognized event may leave them unchanged. For example, a clerk might register a release of a debt that has already been paid. The standards added by a transition form the set $V(t)\setminus V(s)$ and those removed form $V(s)\setminus V(t)$.

Recognition is recorded for the triple $(s,e,t)$. To distinguish an accepted filing from a rejected one when both leave the same balance, the description of the event or its result must preserve that distinction. [Chapter 4](realization.md#preservation-of-recognition) gives the precise condition. If time alone can change which standards apply, we include the passage of time among the possible events.

The four observations give different theories a common vocabulary. So far inertia is the only condition linking recognition to the set of standards in force. A theory may prescribe the permissible acts and leave their ranking open. Another may derive both from the same standards. Two theories can even agree on all four observations and give different reasons for a judgment.

## Theories and kinds

A **theory** specifies a class of models. On a common frame one theory specializes another when every model of the first is a model of the second. Imposing both theories amounts to taking the intersection of their classes. They are compatible precisely when this intersection is nonempty.

Some theories concern several systems at once. For example, a moral limit on law might require a legal system $\ell$ and a moral system $m$ to satisfy $V_\ell(s)\subseteq V_m(s)$ for every $s$, using a common set of standards. If the moral system is hidden, a legal system qualifies whenever there exists a suitable moral system. Without independent restrictions on which moral standards apply, this condition admits every legal system. We can take $V_m(s)=N$ throughout.

More generally, let $p$ retain the observations of interest. A class $H$ permits precisely the observations in its image $p(H)$. Theories with the same image have the same implications for these observations. To infer from an observation that a particular model belongs to $H$, every model giving that observation must belong to $H$.

The order of the operations matters. If two requirements refer to the same hidden moral system, we must impose both before hiding it. Otherwise the first requirement might hold for one moral system and the second for a different one.

A **kind generated from standards** fixes three things.

1. A class $\mathcal F$ of maps $V:S\to\mathcal P(N)$ assigning to each situation its set of standards in force. An initial set and update equations can specify such a map.
2. A rule $\gamma(d(s),V(s))$ giving value and guidance for every actor from the allowed situation data $d(s)$ and the standards in force at $s$.
3. A rule $\rho(b(s,e,t),V(s))$ giving the recognition bit of each possible occurrence from its stated input $b(s,e,t)$ and the standards in force before the event.

A member of this kind has an assignment $V\in\mathcal F$ satisfying inertia for the recognition rule $\rho$. At fixed inputs and rules, $V$ therefore determines the whole system.

Conversely, a family on a common frame admits such rules precisely when equal inputs to each rule always give equal outputs, even across different members of the family. Necessity follows by substitution. For sufficiency take the family's assignments $V$ as $\mathcal F$ and define each rule by the common output at every realized input. Extend the rules arbitrarily elsewhere. To make this a substantive restriction, specify the inputs independently of the answers.

## Choice from a menu

A code can take the form of a preorder on acts. The ranking may depend on the situation only through the information $v_a(s)$ available to the actor. Even a completely specified ranking leaves a choice of decision rule.

A **greatest** act ranks at least as high as every act on the menu. A **maximal** act has no strictly better rival on that menu. If the menu contains just two incomparable acts, both are maximal and neither is greatest. If the two acts are tied, both are greatest as well as maximal. On a universe of just these two acts, observing maximal choices on every menu will therefore never distinguish a tie from incomparability.

### Permission, availability and incentives

A club awards a prize to the highest scoring entrant. Only members may receive it. A visitor scores 10 and a member scores 9. If the club checks eligibility after selecting the winner and makes no replacement, nobody receives the prize. If it compares only eligible entrants, the member wins. A third intervention, reducing the visitor's score by one point, leaves both entrants tied. The scoring rule would then select both entrants before any eligibility check.

Let $M$ be the available acts, $P$ the permitted acts and $C$ a rule for choosing among the available acts. The example separates three operations.

| Operation | Mathematical effect |
|---|---|
| Screen the chosen acts for permission | Keep $C(M)\cap P$. |
| Remove prohibited acts before choosing | Choose from the smaller menu, giving $C(M\cap P)$. |
| Change the merits of the alternatives | Change the comparison used to derive $C$, holding $M$ fixed. |

A rule satisfies **contraction** if a selected act remains selected on every smaller menu that still offers it. Under contraction, $C(M)\cap P\subseteq C(M\cap P)$. The example shows how the inclusion can be strict. The [test for equality](../research/models.md#screening-and-restricting-a-menu) identifies the permission sets for which the order of operations makes no difference.

There is a separate question of evidence. A rule can agree with compliance whenever a permissible act is available yet give a different answer when every option is prohibited. The [smallest-menu test](../research/models.md#agreement-when-compliance-is-possible) shows which comparisons suffice to establish this limited agreement.

A filing service may also choose just one of several permissible days. The [comparison of rules](alignment.md#a-directional-comparison) asks when every choice it permits complies with the club's rule. This weaker requirement has different consequences for rankings and information.

<a name="from-force-to-guidance"></a>

## From standards to guidance

Give each $n$ a set of satisfying acts $P_n(s,a)$, taking all acts when the standard is silent. At fixed $s,a$ put

$$
W(x)=\lbrace n\in V(s)\mid x\notin P_n(s,a)\rbrace,\qquad
xRy\iff W(x)\subseteq W(y).
$$

Under **full compliance** an act is permitted precisely when $W(x)=\varnothing$. The maximal acts are those for which no rival on the menu has a strictly smaller set of violations under inclusion. Whenever the menu contains a fully compliant act, these rules agree. The empty set is a proper subset of every nonempty violation set.

Now suppose only some of the standards are mandatory. An act may violate a recommendation and still satisfy every requirement. Reducing those violations can improve on an already permissible act. The distinction between a deadline and an earlier recommended date in the [filing example](../README.md#preference-permission-and-power) has this form.

Write $L(x)=V(s)\setminus W(x)$ for the standards satisfied. Then $W(x)\subseteq W(y)$ if and only if $L(y)\subseteq L(x)$. Describing the same ranking in terms of satisfaction reverses the inclusion.

**Representation of a preorder.** Every preorder has a representation by violations if the standards may be chosen freely. For each act $z$ introduce a standard satisfied by exactly the acts $x$ with $xRz$. If $xRy$, transitivity ensures that $x$ satisfies every standard satisfied by $y$. Conversely, $y$ satisfies the standard indexed by $y$ by reflexivity. An act $x$ that satisfies all the standards satisfied by $y$ must therefore satisfy this one, so $xRy$.

This is the familiar order embedding by principal sets after identifying ties. [Van Benthem, Grossi and Liu, Definition 2 in the manuscript](https://doi.org/10.1111/theo.12028) give the same inclusion comparison in terms of properties satisfied. [Liu, Theorem 4.4](https://doi.org/10.1007/s10992-010-9168-9) represents preorders with priority graphs. Here the contents are arbitrary sets of acts and we need no priorities. [Removing one named standard](../research/violations.md#withdrawing-a-standard) can distinguish representations that give the same preorder.

<a name="what-do-the-rules-predict-together"></a>

## Joint representation of rankings, permissions and recognition

Consider one **scheme** for generating a system. All live standards enter the violation ranking. Only mandatory live standards constrain permission. Each possible occurrence has a set of eligible grants and counts iff at least one is live at its source. The scheme can also require that one standard being live at a specified situation implies another is live at a specified situation.

**Representation with freely chosen standards.** Fix the situations, actors, acts and possible occurrences. Observe $R,C,T$ everywhere and leave $V$ unobserved. We may choose the standards and implications freely. Contents and mandatory status may vary with the situation, and eligibility for grants may vary with the occurrence. Such a scheme realizes the observations iff at each $s,a$ there is a set $Q\subseteq X_a$ with

$$
C(s,a,\mathcal X)=\mathcal X\cap Q\quad\text{for every menu},\qquad
xRy,\ y\in Q\ \Longrightarrow\ x\in Q.
$$

The first condition makes permission independent of the other offers. The second is [Hansson's positivity condition, Definition 4 and the discussion of permission](https://doi.org/10.1023/A:1004233913104), applied here to acts. The joint question is whether the **same standards** can account for the specified comparisons and the entire menu rule while accommodating the indicated powers. We can read $Q$ from the singleton menus. **Every pattern of recognition on the frame is possible**, even with the same standards in force everywhere.

**Proof.** For necessity take the acts that satisfy every mandatory live standard. If $xRy$, then $x$ satisfies everything $y$ satisfies.

For sufficiency keep one standard per pair $(a,z)$ in force everywhere. It is silent for other actors. At $s$ let actor $a$ violate it by doing $x$ exactly when $zRx$. Thus the indices of violations are the $z$ at least as good as $x$. Inclusion gives the desired ranking by transitivity in one direction and the index $z=x$ in the other. Make the standard mandatory exactly when $z\notin Q$. An act in $Q$ violates no mandatory standard by the displayed implication. An act outside $Q$ violates its own mandatory standard. The [local construction](../research/violations.md#a-ranking-and-a-permission-threshold) even gives a smallest stock for all permission thresholds at a fixed ranking.

Add one permanently live grant with no conduct requirements. Make it eligible precisely on the occurrences marked by $T$. This realizes the specified recognition pattern. Since $V$ is constant, inertia holds. $\square$

Suppose filing on Thursday ranks strictly above filing on Friday. Permitting Friday while barring Thursday in the same situation refutes this scheme. Permitting Friday when it is the sole option but barring it when Thursday is offered also refutes it, even though choosing maximal acts can produce exactly that pattern.

A moral example illustrates why the interpretation of the ranking matters. In [Horton's rescue case](https://discovery.ucl.ac.uk/id/eprint/1572485/), a person can save one child or both at the same great sacrifice. Start with the judgments that walking away is permissible and saving just one is forbidden. Horton himself withdraws the first permission for someone willing to make the sacrifice to save one. Positivity fails if saving one ranks above walking away in the comparison we are trying to represent. This is a substantive judgment about which comparison to use. [Separating benefit from personal sacrifice](../research/ethics.md#the-cost-of-a-rescue) gives a different model and a second test involving a change of menu.

The proof writes the observations into the contents and eligibility lists. It therefore gives no evidence that a real grant authorized any particular filing. The [fixed-stock test](realization.md#existence-and-uniqueness-from-partial-observations) takes these inputs independently and asks whether one assignment $V$ can account for all the observations. For example, if contents and mandatory status stay the same across an unrecognized step, inertia guarantees the same permissions on the same menu.

## Sources and memory

**What determines which standards apply.** Given a view $u:S\to I$, write $\mathrm{Dep}(u)$ for assignments $V=f\circ u$. Situations with the same input then have the same standards in force. Suppose social facts $u$ determine the legal standards and each of these must also belong to the given set $V_m(s)$ of moral standards. The greatest legal assignment satisfying both requirements is

$$
V_{\max}(s)=\bigcap_{t:\ u(t)=u(s)}V_m(t).
$$

Every candidate lies below the intersection since it has one value across the class. The intersection itself is constant there and respects the bound. For example, if two situations agree socially but only one admits a duty morally, the legal system cannot impose it even there.

**A limit of this test.** Suppose the explanation of which legal standards apply uses social facts $u$ and a moral principle $m$, through $V(s)=g(u(s),m(s))$. If $m$ is constant throughout the situations compared, put $f(i)=g(i,m_0)$. Then $V=f\circ u$ even if the principle is essential to the explanation. More generally let $w(s)=(u(s),m(s))$. Then $\mathrm{Dep}(w)=\mathrm{Dep}(u)$ whenever $m$ itself factors through $u$. [Chilovi, p. 59, discussing Greenberg's objection](https://diposit.ub.edu/server/api/core/bitstreams/297fbcd1-6172-4aeb-8136-a2e32ddfdca4/content#page=68), explains why this matters for legal positivism. A test of which differences can occur together cannot by itself tell us what grounds the law.

**Memory across successive events.** On a forest of finite histories, fix root inputs $u(s_0)$ and event inputs $b=(u(t),\text{event facts})$. Consider three increasingly permissive restrictions.

| Restriction | How to determine $V$ |
|---|---|
| Present facts suffice | $V(s)=f(u(s))$ |
| The current standards suffice as memory | $V(s_0)=\iota(u(s_0))$, then $V(t)=\Phi(b,V(s))$ |
| The input history suffices | A function of the root input and successive event inputs |

The middle condition asks for a common update. It holds iff identical root inputs give the same initial set of standards and identical pairs $(b,V(s))$ always give the same successor set $V(t)$. Define the maps on realized inputs to prove sufficiency. The first condition implies the second by reading only target facts. The second implies the third by induction. With constant facts, one repeated event and one standard, the successive bits $010$ require memory. The bits $001$ require more memory than the current bit supplies.

<a name="what-could-make-a-system-law"></a>

## Law, morality and convention

The frame matters. If an office and a club have identical structure up to renaming, no invariant definition separates them. Here are three specifications. They can be compared without assuming that every moral code, convention or legal system has the indicated form.

| Account | What determines which standards apply | Change |
|---|---|---|
| Equal concern | Among a fixed finite nonempty family of codes, minimize total loss over a finite population, resolving ties consistently | Recompute on a new loss table |
| Convention | A specified group practices a profile, and it is common knowledge that the profile is practiced and that it and some alternative are strict equilibria | Recompute from practice, information and payoffs |
| Public institution with delegated powers | A founding stock includes grants to offices whose combined jurisdiction covers the population even if voluntary memberships change | An in-jurisdiction act by an occupant with a live grant transmits standards through a specified relation $H_e$. Otherwise the same standards remain in force |

For the first two take one standard per proposed requirement, recognize changes to the indicated inputs and require compliance. For a convention the required act is a joint profile. A strict equilibrium makes each unilateral deviation worse for its actor. Common knowledge here means truth at every situation reachable by successive steps between situations some group member cannot distinguish.

Use the violation preorder throughout. For the third account permit the maximal options and use $V(t)=H_e[V(s)]$ on recognized acts. Here the brackets denote direct image. Include identity pairs for standards to be retained. On a tree with fixed transmission relations the founding standards and the recognition rule determine $V$ uniquely by induction. At each step the rule checks for a grant among the standards already in force. This is the generation part of a [stronger institutional account](../research/law.md#a-public-institution) that additionally demands effective enactment and settlement.

At fixed practice, information and payoffs, a change in the loss minimizer can change the moral standards while leaving the convention intact. A public switch between equilibria at fixed losses can change the convention while leaving the moral standards intact. But these distinctions can cut across the labels. A promise can create a moral obligation lasting until release. Customary law can depend on current practice and public application. Acceptance as law within a stipulated community offers another test, leaving the community's legal status as an input.

### Legal origins under the moral impact account

Consider a [moral impact account](../research/law.md#law-and-morality-as-a-pair) on a tree of finite histories. Fix a set $D$ of duties. A duty in $D$ becomes legally binding when a designated, legally recognized institutional event creates it as a new moral duty. It remains legally binding until the moral duty lapses, at which point the legal duty ends too. There are no other origins for these legal duties. The account implies the moral bound on $D$.

Hiding unrestricted morality leaves **exactly two conditions** on otherwise admissible legal systems. No duty in $D$ is initially live, and additions occur only at designated events. Necessity follows by tracing each duty to its origin. Conversely take the moral duties at each history to be exactly the legally binding duties in $D$ and recognize every occurrence morally. Legal inertia already guarantees recognition of every addition. Induction gives precisely the proposed legal duties.

If the moral system must use the same assessment wherever specified facts agree, copying the legal history may be impossible. The [restricted test](../research/law.md#when-moral-assessment-has-limited-inputs) identifies exactly which facts can be shared across histories without a contradiction.

**Scope of the model.** [Greenberg's discussion of pre-existing moral obligations](https://yalelawjournal.org/article/the-moral-impact-theory-of-law) also includes duties altered or reinforced by legal institutions. An enactment can add a reason to honor an existing duty while the duty remains morally binding throughout. A comparison of membership before and after the event misses that change. The result here concerns new entries only.

If the impact requirement covers every standard including grants, it conflicts with an institution that needs a live grant for any change and must have an effective enactment. No first grant could arise. Restricting it to duties leaves room for founding powers.

### Joint effects of founding grants

Fix the same transmission relations and recognition outcomes across changes of founding basis. Let $A_L(w)$ be the duties in force after the same sequence $w$ from basis $L$. Then

$$
A_{L\cup L'}(w)=A_L(w)\cup A_{L'}(w).
$$

Every step is a direct image or the identity, and intersection with the duty stock also distributes over unions. A duty needing two founding grants together refutes this model even with arbitrarily many silent standards. It can arise immediately if one grant enables recognition while the other transmits the duty. One fixed gate can give different recognition outcomes on different incoming stocks.

**Relation to dataflow analysis.** The fixed sequence uses the familiar composition of union-preserving maps. In the finite setting [Reps, Horwitz and Sagiv, Theorems 3.3 and 3.5](https://web.stanford.edu/class/archive/cs/cs295/cs295.1086/papers/p49-reps.pdf#page=5) represent distributive dataflow functions by relations and compose them along paths. Our transmission step is the case with no output from the empty stock. A rejected step uses the identity relation. The question about authority is when the same sequence of relations applies under a change of basis.

**Variation in recognition.** Suppose an act in jurisdiction counts exactly when some live grant authorizes it. Keep jurisdiction facts and transmission relations fixed. If every act of $w$ counts from each of $L,L'$, then each also counts from their union and the equality still holds. At every step the combined stock is the union of the two stocks, so it contains an authorizing grant and the next direct image again preserves that union. Thus a duty unique to the combined basis can refute independent transmission even when grants can lapse. The [full test](../research/force.md#when-authorized-histories-differ) also uses which acts would count next.

If we observe only the duties after each attempted act, the [hidden recognition test](../research/recognition.md) distinguishes unavoidable rejection from an inconsistent transmission account. The test uses observations from later events as well as the ones immediately after the attempt.

## Power and outcome

Suppose event $e$ represents an attempt at act $x$ intended to put the successor in $Y$. Three tests are distinct.

- Permission asks whether the act belongs to $C(s,a,\mathcal X)$.
- Success conditional on recognition, with some recognized result, requires $\varnothing\ne T(s,e)\subseteq Y$.
- An attempt guaranteed to be recognized and to succeed requires $\varnothing\ne U(s,e)=T(s,e)\subseteq Y$.

For example, a timely filing can register a claim whenever the office receives it, yet delivery may fail. With $U=\lbrace t,t'\rbrace$ and $T=Y=\lbrace t\rbrace$, the second condition holds and the third fails. The rule can prohibit the filing in either case. For a target concerning only the resulting state, drop the demand for recognition and test $\varnothing\ne U(s,e)\subseteq Y$.

The [next chapter](cases.md) uses the second test for the effect of a ruling and asks separately whether the judge ought to issue it.

---

[Reading guide](README.md) · [Proof guide](../Normative/README.md) · [Next chapter](cases.md)
