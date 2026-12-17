# Obligations over time

The club missed the pickup. The visiting team hired a taxi, and the panel ordered the club to reimburse the fare. The treasurer's records show no payment in the first thirty days.

Under an order to pay **within thirty days**, those records establish a breach. Under an order to pay **eventually**, they establish that the duty is still outstanding. Even a hundred years of the same entries would leave the second question open.

Assume the records are complete and accurate, the order has taken effect, and there is no release, suspension or excuse. We will relax the assumption about records first.

## Complete histories and finite records

A history $h$ describes a complete course of events. A requirement $P$ is the set of histories that meet it. For each history, $E(h)$ lists the records that an observer could obtain. For a set $T$ of histories write

$$
R(T)=\bigcup_{h\in T} E(h).
$$

For now a record can be a complete sequence of daily entries up to a particular date. It could also be a copy of that sequence with the payee's name removed. For a record $i$ that can actually occur, there are three possibilities.

| Evidence about $P$ | Explanations of the record |
|---|---|
| Compliance established | $i\in R(P)$ and $i\notin R(P^c)$ |
| Violation established | $i\notin R(P)$ and $i\in R(P^c)$ |
| Pending | $i\in R(P)\cap R(P^c)$ |

A record with no explanation calls the model or the evidence into question. The three answers above are the familiar [finite-prefix verdicts](https://doi.org/10.1145/2000799.2000800) when the record is the history so far. With incomplete evidence, *pending* can also mean that the deadline passed and the record cannot tell us who was paid.

A panel may apply a [standard of proof](cases.md) that warrants a finding before the record settles the matter in this sense. A finding may in turn create the reimbursement duty. These are three different stages in the case.

## Safety and liveness

Take histories to be infinite sequences, and $E(h)$ to contain exactly the finite prefixes of $h$, including the empty one. A prefix of length $d$ gives the first $d$ entries. We use [Alpern and Schneider's terminology](https://cs.nyu.edu/~apanda/classes/sp26/papers/alpern85defining.pdf).

- A **safety property** has finite evidence of each violation. Every history outside $P$ has a prefix that no history in $P$ shares.
- A **liveness property** leaves compliance possible after every finite prefix. Every prefix extends to some history in $P$.

The distinction turns on the evidence of failure. A requirement to *do* something by a deadline can be safety just as a prohibition can. The distinction between achieving a result and maintaining a condition, used in [Hashmi, Governatori and Wynn, Definitions 5 and 6](https://www.governatori.net/papers/2014/ruleml2014ec.pdf#page=4), answers another question.

For the taxi fare take one bit per day, with $1$ recording payment. Count days from zero and let $d$ be the number of days allowed. The two orders specify

$$
P_d=\lbrace h\mid \exists j<d,\ h(j)=1\rbrace,\qquad
P_\infty=\lbrace h\mid \exists j,\ h(j)=1\rbrace.
$$

The first $d$ bits settle $P_d$ either way. For $P_\infty$, a single payment settles compliance. Any finite sequence of zeros permits both payment tomorrow and nonpayment forever. Consequently $P_d$ is safety and $P_\infty$ is liveness. The all-zero history violates the second order even though every finite record of it is pending. [Lean checks both verdicts](../Normative/Temporal.lean).

**Time and termination.** A day here always passes in one step. In an event log a rule triggered by a deadline event also needs an account of whether the event must occur. Allow the clock to stall forever and one can wait forever without observing a missed date. Likewise, a process can close a file permanently. If a closing entry rules out later payment, an unpaid closure is already finite evidence against eventual payment on that space of histories. For a finished case one can repeat an explicit terminal state forever. Specify these conventions before classifying a rule.

**Late performance.** A payment on day forty can settle the debt while leaving the earlier breach of the thirty-day order intact. The [rules for default and cure](../research/performance.md#the-effect-of-default-on-a-duty) determine what the club owes after the deadline. They need not rewrite the history of compliance.

## The information preserved by a record

Suppose an investigator can learn the entire set of finite records an institution can produce. This is stronger than collecting any particular finite sample. It can still leave some questions unanswered.

For any record map $E$ define

$$
\overline T=\lbrace h\mid E(h)\subseteq R(T)\rbrace .
$$

Every record from such a history has an explanation in $T$. The explanation can differ from record to record. We have $T\subseteq\overline T$ and $R(\overline T)=R(T)$. Hence $\overline T$ is the largest family of histories with the same records.

**Preservation theorem.** The conclusion “every history meets $P$” is preserved under every replacement of a family by another with the same possible records if and only if every violation of $P$ has a refuting record.

*Proof.* If the replacement includes a violating history, its refuting record must also occur in the original family. Conversely, if a violating history has no refuting record, add it to $P$ itself. This changes universal compliance while leaving the possible records unchanged. $\square$

For full prefixes this characterizes safety. For a redacted register it characterizes the violations that register can expose. An underlying safety violation can become impossible to establish from a particular register. For example, a transfer on day twenty to the wrong team violates the order if no later payment is made by the deadline. Redacting the payee can hide that violation indefinitely.

**Decomposition.** With prefix records, $\overline P$ is the least safety property containing $P$. It admits precisely those histories with no finite evidence of violation. The classical decomposition is

$$
P=\overline P\ \cap\ \bigl(P\cup(\overline P)^c\bigr).
$$

Every prefix either has a compliant extension or itself rules out compliance, in which case every extension belongs to $(\overline P)^c$. Thus the second factor is liveness. The same [proof](../Normative/Temporal.lean) works for any choice of record map when refutation and compatibility are understood relative to those records.

This generality is covered by [Manolios and Trefler, Theorem 2](https://www.khoury.northeastern.edu/~pete/courses/Formal-methods/2004-Spring/handouts/podc-lattice-theoretic-safety-liveness.pdf#page=4). Their decomposition works with a closure operator on a Boolean algebra. Here the algebra is the power set of histories. The map $T\mapsto\overline T$ is extensive and monotone by definition, and applying it twice gives the same result because $R(\overline T)=R(T)$. Their closed elements are exactly the requirements with refuting records for every violation.

## The deadline implicit in a guarantee

Return to the single outstanding fare. Consider a family $T$ of possible payment histories. Suppose we want to infer that payment is guaranteed from the set of possible finite payment records alone.

**Theorem.** When the observer sees **only the sequence of payment bits**, every family with the same finite records as $T$ guarantees eventual payment if and only if one finite deadline works throughout $T$.

$$
\bigl(\forall U,\ R(U)=R(T)\ \Rightarrow\ U\subseteq P_\infty\bigr)
\quad\Longleftrightarrow\quad
\exists d,\ T\subseteq P_d.
$$

*Proof.* A common deadline is preserved by the safety theorem. In the other direction, if no deadline works, then for every $d$ a history in $T$ starts with $d$ zeros. Adding the all-zero history changes no finite record and defeats the guarantee. $\square$

For instance, the club could commit in advance to a finite payment day of its choosing, with no upper bound. Every history then pays. A second arrangement also permits endless postponement. An observer of the payment bits sees exactly the same finite records in both. This argument allows arbitrary families of histories. If a model requires every history compatible with all its finite prefixes to be present, the first family is excluded by that assumption.

## Visible and hidden deadlines

Suppose the order specifies a binding deadline $d$ at the outset. Different orders can give different dates. With the date in every record, the requirement

$$
D=\lbrace(d,h)\mid h\in P_d\rbrace
$$

is safety. To establish failure in a particular case the auditor need only check the first $d$ entries against that case's order. No bound on the dates used by the panel is needed. This gives a counterexample to the preceding theorem if we enlarge the records. Take all pairs with $d>0$ and payment on the last allowed day. Any family with the same dated prefixes still pays by its announced deadlines, although no common deadline works.

Now remove the dates and ask which histories still admit a compliant explanation. The [projection in Lean](../Normative/Temporal.lean) gives

$$
\lbrace h\mid \exists d,\ (d,h)\in D\rbrace
=\bigcup_d P_d=P_\infty.
$$

Hiding the date in each case turns this safety requirement into a liveness requirement. A payment observed on day forty is compatible with some deadline. It gives no assurance that the club met the deadline the panel actually set.

If the panel used **one undisclosed deadline throughout**, the same explanation must work in every case. For a family $T$ this means $\exists d\ \forall h\in T,\ h\in P_d$. A separate date for each case gives $\forall h\in T\ \exists d,\ h\in P_d$. The difference between these two readings is the starting point for [hyperproperties](../research/hyperproperties.md).

## Opportunity and control

Suppose the dispatcher can submit a reimbursement request today. The office can either pay or defer, and after deferral the same options remain. Payment is always **possible**. If every sequence of deferrals is allowed, no submission policy **guarantees** payment. If the office must eventually process a continuously pending request, the same submission can give a guarantee. The assumption about the office changes which complete histories are admitted.

For an available strategy $\pi$ write $T_\pi$ for its possible complete histories. An opportunity to succeed requires some $\pi$ with $T_\pi\cap P\ne\varnothing$. A guarantee requires some $\pi$ with $\varnothing\ne T_\pi\subseteq P$. This is the existing [guarantee test](../Normative/Power.lean) with histories as outcomes. To describe an actor's control, strategies must use only the [reports available when each choice is made](../research/interfaces.md#complete-histories-and-available-strategies). The actor cannot choose a different strategy for each hidden future.

The question whether **one** strategy works across cases brings us to [requirements on families of histories](../research/hyperproperties.md).

[Reading guide](README.md) · [Proof guide](../Normative/README.md) · [Earlier decisions and responsibility](responsibility.md)
