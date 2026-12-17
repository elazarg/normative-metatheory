# Objects of moral assessment

An act, an intention, a consequence, a policy, a relationship and a character can each be the object of assessment. A moral theory may rank one and derive guidance for another. All sets in the examples are finite. Take comparison menus to be nonempty.

## Acts and consequences

Fix acts $x$, affected parties $a$, and losses $l_a(s,x)$, possibly expectations under a fixed distribution over consequences. At a given situation write $l_a(x)$ for brevity.

| Assessment | One ranking or admissibility condition |
|---|---|
| [Outcome comparison](expressiveness.md#2-a-common-ranking-of-consequences-is-testable) | Pull a common preorder back along the consequence map. |
| Pareto comparison | $xRy$ iff $l_a(x)\le l_a(y)$ for every $a$. |
| Additive welfare | Minimize $\sum_a w_a l_a(x)$ with fixed positive weights. |
| Personal objections | For a menu $\mathcal X$ of proposals minimize $\max_a(l_a(x)-\min_{y\in \mathcal X}l_a(y))$. |
| [Directed constraints](roles.md) | Retain acts satisfying the duties owed to each party. An explicit priority model can apply a second comparison inside that set. |
| Relational concern | Weight losses by $w_{ba}=1+\lambda c_{ba}$ for decision maker $b$, where $c_{ba}\ge0$ measures a specified relation of care or dependence and $\lambda>0$. |

The objection model uses an individual’s loss relative to their best available proposal. It illustrates a question in [contractualism](https://plato.stanford.edu/entries/contractualism/) about justification to each person. The last row models one aspect of [care ethics](https://plato.stanford.edu/entries/feminism-ethics/). Once $b$ is fixed it is just weighted welfare. With identical outcomes and two decision makers caring especially for different parties, it can reverse the comparison, defeating a common agent-independent ranking of those outcomes.

**Separations.** Every positive weighted optimum is Pareto maximal. The converse fails for losses $(0,3),(2,2),(3,0)$. The middle option is undominated, yet always costs more than the average of the other two. Unit weights favor the extremes. The objection test uniquely favors the middle.

Moreover the objection test here need not maximize any fixed preorder over acts. On the pair $(0,4),(3,2)$ the maximum objections are $2,3$. Add $(10,0)$ and they become $4,3,10$. The old loser becomes the unique winner despite the first option still being present. Maximal choice cannot do this since removing rivals preserves maximality. The menu was part of the moral assessment.

## The cost of a rescue

[Horton](https://discovery.ucl.ac.uk/id/eprint/1572485/) describes two possible rescues requiring the same grave sacrifice. Write $w$ for walking away, $a$ for saving one child and $b$ for saving both. Two plausible judgments are that $w$ is permitted and $a$ forbidden when all three acts are available. Compare [Wessels on supererogation](https://www.cambridge.org/core/journals/royal-institute-of-philosophy-supplements/article/abs/beyond-the-call-of-duty-the-structure-of-a-moral-region/37FCED1471711C0B1B400C6F75C59E46) and [Knoks on reasons that can justify an act without requiring it](https://doi.org/10.1093/pq/pqaf094). The two judgments pose a problem for a representation that fixes permission independently of willingness.

**Horton's own proposal.** In [claim (6), pp. 5–6](https://discovery.ucl.ac.uk/id/eprint/1572485/1/The%20All%20or%20Nothing%20Problem.pdf#page=5), willingness matters. Someone unwilling to make the sacrifice for either child may walk away. Someone willing to pay that cost to save one ought to save both. The example below holds the initial judgments fixed to test their representability. To model Horton's answer instead, include willingness in the situation. One way to encode the proposal on the full menu is to allow $\lbrace w,b\rbrace$ for someone unwilling to make the sacrifice and only $\lbrace b\rbrace$ for someone willing to save one. This is dependence on a fact about the person, distinct from a change of menu.

**The initial judgments.** Set willingness aside for the following test of the choice data.

| Act | Children saved $B$ | Personal cost $K$ |
|---|---:|---:|
| $w$ | 0 | 0 |
| $a$ | 1 | 1 |
| $b$ | 2 | 1 |

The numbers encode orders only. Keep the ranking by benefit visible. For choice, allow an act unless another available act saves at least as many at no greater cost, with one strict improvement. This is maximal choice for the product order on $(B,-K)$. The full menu permits $w,b$. On $\lbrace w,a\rbrace$ it permits both. The model tests two distinct assumptions.

- **Positivity.** On the full menu $a$ produces a better outcome for the children than $w$ does. Permission fails [Hansson's positivity condition](https://doi.org/10.1023/A:1004233913104) relative to that ordering. The objection disappears for the product order, where the two acts are incomparable.
- **Menu independence.** If saving both becomes impossible, permission for $a$ changes. No change of ranking alone can explain this by a fixed set of mandatory standards. Holding the menu fixed and deciding against $b$ is a different case. Horton asks about this conditional question too. The table supplies no rule for what someone ought to do given a refusal.

These failures are independent. Freezing the full-menu permissions on every smaller menu keeps the failure of positivity alone. Choosing the greatest benefit available respects positivity among the offered acts and fails menu independence.

**The largest part of a ranking that respects a policy.** Fix a preorder $R$ and a set $Q$ of permitted acts. Suppose we can withdraw comparisons but cannot add any. The greatest subpreorder of $R$ for which $Q$ is upper is

$$
xR_Qy\quad\Longleftrightarrow\quad xRy\ \land\ (y\in Q\Rightarrow x\in Q).
$$

The implication is itself reflexive and transitive. Every comparison deleted by the formula would violate positivity. Equivalently add one standard with content $Q$ to a violation representation of $R$ and make it the only mandatory standard. For the full rescue menu this operation removes the comparison of $a$ above $w$ but leaves $b$ above $w$, whereas the cost model makes $b$ and $w$ incomparable. The two accounts of the full-menu permissions disagree even on the ranking. For several policies on the same domain, intersect these subpreorders.

## Rules and courses of conduct

Take situations with probabilities $p_s>0$, acts $X$, and welfare $u(s,x)$. A simple [rule evaluation](https://plato.stanford.edu/entries/consequentialism-rule/) chooses from a nonempty family of codes. Each code $d$ induces conduct $\sigma_d(s)$ and has cost $k_d$ of operating it. Compare codes by

$$
W(d)=\sum_s p_s u(s,\sigma_d(s))-k_d .
$$

Conduct may include the effects of imperfect uptake. Read a selected code’s prescriptions separately from its predicted conduct. Under perfect deterministic uptake, zero costs and prescriptions equal to conduct, **the best code attains the actwise optimum iff some available policy chooses an optimal act everywhere**. Subtract its welfare from $\sum_s p_s\max_x u(s,x)$. Each gap is nonnegative and every weight positive. When every policy on a view is available, existence is exactly [uniform followability](plans.md#feasibility-of-compliance-under-limited-information) for the sets of optimal acts. Hidden circumstances alone can separate rule and act evaluations.

## Intention, character and exemplars

For one model of [intention-sensitive constraints](https://plato.stanford.edu/entries/ethics-deontological/) let an act have outward part $x$ and intended ends $M\subseteq Y$. Let $H\subseteq Y$ be forbidden ends and $O(s,x)$ the realized outcomes. Compare $M\cap H=\varnothing$ with $O(s,x)\cap H=\varnothing$. An unintended harm and a frustrated harmful intention separate the tests in opposite directions. An exact judgment about intention survives projection to outward acts iff all possible intentions for the same $(s,x)$ agree on avoidance of $H$. To coincide with the outcome judgment they must also agree with it.

In an exemplar model inspired by [virtue ethics](https://plato.stanford.edu/entries/ethics-virtue/), let a character $\theta$ have a disposition $\sigma_\theta:I\to X\times 2^Y$ and an independently specified vector of trait assessments $t(\theta)\in\mathbb R^r$. Compare characters componentwise on the traits. For a nonempty stock of candidates let $E$ be its Pareto-maximal characters. Define

$$
P_E=\lbrace\pi_X\circ\sigma_\theta\mid\theta\in E\rbrace,\qquad
C_E(i)=\lbrace\sigma(i)\mid \sigma\in P_E\rbrace.
$$

Following one exemplar requires a policy in $P_E$. Acting as some exemplar would in each case requires only membership in $\prod_i C_E(i)$. They coincide exactly under the [replacement criterion](plans.md#exact-reduction-to-local-guidance). Two exemplars consistently choosing opposite actions permit switching under the second reading alone. Conversely **every** nonempty policy set has an exemplar representation with unrestricted characters and traits. Use one character per policy, all tied. Independent trait or motive data give the account empirical or normative restrictions beyond that representation.

Projecting further to outward conduct erases differences between characters with identical behavior and different intentions. Evaluating the agent can still distinguish them. Applying the same comparison to motives, acts and agents is an additional hypothesis.
