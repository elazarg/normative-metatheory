# Responsibility for a missed inquiry

The club owes the visiting team a bus. The team is waiting at the east gate. The dispatcher sends the bus west. By the time the mistake comes to light, the driver cannot get back in time.

Three people at the hearing make three observations.

- Sending the bus east would have allowed the driver to collect the team.
- The dispatcher had no way of telling which gate to choose at noon.
- The dispatcher could have called the team that morning.

All three can be right. To see what each establishes, we need to follow one person through two decisions.

## The decision at noon

Suppose the team stays at the gate it chose in the morning. Both gates are reachable. Sending the bus to the team's gate counts as performance of the [obligation](recovery.md). The table gives the outcome of each possible dispatch in each situation.

| Where the team waits | Send east | Send west |
|---|---|---|
| East | Collected | Missed |
| West | Missed | Collected |

Read **across** the first row. Holding the circumstances fixed, changing just the dispatch would have prevented the failure. This is a *but-for* comparison. The choice of destination made a difference. In [collective decisions](../research/causes.md#contribution-to-a-collective-decision), a person can have the power to secure an outcome even when their actual contribution made no such difference.

Now cover the row labels. The dispatcher must pick a column. Each column fails somewhere. Even a complete understanding of the table leaves the dispatcher unable to guarantee collection.

Write $A(s)$ for the available acts that would succeed in situation $s$. Let $s_*$ be the actual situation and $B$ the nonempty set of situations consistent with what the dispatcher can consult at noon, with $s_*\in B$.

| Claim | Test |
|---|---|
| There was a way to succeed in the actual case | $A(s_*)\ne\varnothing$ |
| There was a way to succeed in each possible case | $\forall s\in B\ \exists x\in A(s)$ |
| One act was sure to work on the available information | $\exists x\ \forall s\in B,\ x\in A(s)$ |

Each line implies the one above it. The gates separate the last two. To separate the first two, close the road to the west gate in the second row only. The eastbound bus would still have succeeded in the actual case.

The table makes a [causal assumption](../research/causes.md#matching-outcomes-across-interventions). If all we learned from trials was that buses sent either way sometimes succeed and sometimes fail, the explanation might be quite different. Suppose the team is collected by a backup vehicle whenever one is available and otherwise goes uncollected, regardless of the dispatch. We get the same two lists of possible outcomes. In that explanation, changing the dispatch never helps.

## From the morning call to the noon decision

A *procedure* $q$ specifies what the dispatcher does in the morning. We keep three consequences of that choice.

| Symbol | Meaning |
|---|---|
| $K_q(s)$ | The possible reports available **at noon**, including silence when possible |
| $F_q(s)$ | The final acts still physically available |
| $Y_q(s,x)$ | The outcome of taking final act $x$ after procedure $q$ |

A situation can include the whole background history needed to evaluate these alternatives. If the same delay affects both reception and travel time, include that delay in the background. Otherwise the model could combine a prompt reply with travel conditions possible only after a long wait.

For a goal $G$, put

$$
A_q(s)=\lbrace x\in F_q(s)\mid Y_q(s,x)\in G\rbrace,\qquad
B_q(i)=\lbrace s\mid i\in K_q(s)\rbrace.
$$

Each possible report $i$ leaves the dispatcher a set of possible situations $B_q(i)$. These sets can overlap. A procedure *allows a guarantee* if

$$
\forall i\text{ with } B_q(i)\ne\varnothing,\qquad
\bigcap_{s\in B_q(i)} A_q(s)\ne\varnothing.
$$

Choose a response from each intersection. Conversely, any successful response rule supplies such a choice. This is the [report test from chapter 4](realization.md#overlapping-reports). It assumes the dispatcher can implement any such rule. [Limits on attention or computation](../research/capacity.md#capacity-as-a-family-of-feasible-tasks) can restrict those choices.

| Morning procedure | Information at noon | Guarantee |
|---|---|---|
| Skip the call | No reply | No |
| Call and retain the answer | The correct gate | Yes |
| Call, with a possible timeout at either gate | A gate or silence | No |
| Call and forget the answer | No accessible reply | No |
| Wait for confirmation past the departure deadline | The correct gate | No |

The last row gives exactly as much information as the second. It leaves no successful act. The [comparison of procedures](../research/inquiry.md#comparison-when-inquiry-changes-the-options) tests replacement even when investigation changes the remaining options.

### A message to a later self

Suppose the dispatcher did call and heard the answer. Between hearing it and acting, the dispatcher might remember it, put it in the log, or lose it. Assume that when the reply is lost, the dispatcher has no other trace of the call. To an investigator who sees only the decision problem at noon, total forgetting and skipping the call are indistinguishable.

Now let the team move between gates. At noon a notice says only whether the team has changed gates. With the morning gate in memory the dispatcher can use the notice. Without it, “moved” is consistent with either destination. Conversely, perfect recall of the call alone no longer settles the current gate.

The [retrieval test](../research/capacity.md#messages-to-a-later-self) covers all three cases. One can ask whether a person can recover what they heard, whether it was true when spoken, and whether it remains true. The answers can differ.

## A rule for tracing a failure

Suppose the club's dispatch code requires a morning check. Let $Q$ be the feasible morning options and $C(Q)\subseteq Q$ the [permitted choices](systems.md) for this dispatcher at that point. Take these as fixed across the possibilities under consideration. The code may come from an employment rule, a professional standard or another source. The physical table alone cannot supply it.

Here is one deliberately demanding rule. Trace the failure to the earlier choice $q$ when all of the following hold.

1. The dispatcher chose $q\in Q$ outside $C(Q)$.
2. The actual report and dispatch were possible under $q$, and collection failed.
3. The actual report left no single sure way to collect the team.
4. A single procedure in $C(Q)$ would have allowed a guarantee over all the morning possibilities.

In the example with just two choices, skipping and checking, the test has a simple exact form. Given the failed westbound dispatch after skipping, the rule applies **if and only if** skipping was forbidden, checking was permitted, and the check allowed a guarantee. There is only one possible alternative. If checking was optional, the first condition fails. If a reply could have gone missing, the last condition fails even when the dispatcher broke the rule.

**Two consequences.** Suppose inquiry changes only the information. Then the successful alternative supplies a safe act in the actual case, and the same act was available after skipping. Also, no report from the successful procedure can leave *all* the situations in the actual report together. If it did, its sure response would work throughout the actual report, contradicting condition 3. These conclusions still hold if the alternative can only remove safe acts. If it can create them, the explanation may instead be physical. Booking a second bus can solve the problem without telling anyone which gate to choose.

**Ability and conduct.** Imagine two dispatchers who both send the bus west on silence. One follows a radio reply. The other always sends the bus west. The same successful plan was available to each. Only the first would have collected the team had the morning call been made. The [tests for an observed response](../research/communication.md#an-observed-response) show exactly what one observed choice tells us about this counterfactual.

## The limits of a noon record

Keep the same failure, dispatcher and code. Add a third morning option. The code requires a call and leaves the log optional. Suppose an unrecorded reply is always forgotten and a logged reply is always accessible.

| Morning action | Permitted | Noon report | Tracing rule after the failed dispatch |
|---|---|---|---|
| Omit the call | No | Blank | Applies |
| Call without logging | Yes | Blank | Does not apply |
| Call and log | Yes | Correct gate | A sure response exists |

The first two rows have the same report in **every** situation. They also have the same available acts and the same table of consequences. In the first row, calling and logging was a permitted way to secure collection. In the second, the dispatcher complied with the code. Even a complete description of the noon decision problem cannot identify the assessment. This is a [failure of the representation test](realization.md#correspondence-between-two-descriptions) with a fixed norm. The [Lean counterexample](../Normative/Dispatch.lean) uses exactly that test.

The third option also reveals a choice between theories of responsibility. The rule above requires *some* permitted procedure that allows a guarantee. A stricter rule requires at least one permitted procedure and demands that *every* permitted procedure allow a guarantee. The stricter rule implies the first and they agree when exactly one procedure is permitted. Here they differ on the omitted call. The first asks whether the dispatcher passed up a safe way to comply. The second asks whether compliance itself would have left a safe plan.

## Earlier opportunities in the literature

[Heitzig and Hiller, Fig. 2 and p. 24](https://arxiv.org/pdf/2007.07352#page=24) compare a choice under uncertainty with the same choice preceded by an opportunity to learn. In their example, learning permits a strategy with no risk of the undesired result. Passing up that opportunity affects some measures of backward responsibility even when a measure based only on causation is unchanged. Their measure based on deviation from a minimax strategy can count the earlier decision even after a lucky outcome. Our rule requires actual failure and a violation of the dispatch code. Making the call optional therefore changes our verdict while leaving the strategies and outcomes fixed.

[Chockler and Halpern, Example 3.8](https://arxiv.org/pdf/cs/0312038#page=11) compare a doctor's actual knowledge with the knowledge the doctor should have acquired, including by checking a patient's blood pressure. They evaluate blame relative to the chosen state of knowledge. Here the requirement to check enters through $C(Q)$, and the counterfactual concerns what the dispatcher could have guaranteed after checking. The rule supplies no numerical degree of blame.

## Scope of the assessment

The club's duty to the team, the dispatcher's duty to check, and the consequences of a failure can fall on different [parties](../research/roles.md). A rule might require the club to pay for a taxi even if every employee acted properly. A code might also require taking a reasonable chance of success. The guarantee test would miss that case.

The tracing rule evaluates an opportunity under a specified norm. An assessment of personal blame may also require evidence about awareness of the risk, understanding of the procedure, coercion or excuses. [Research on culpable ignorance](https://plato.stanford.edu/entries/moral-responsibility-epistemic/) examines when an earlier failure to learn can itself be culpable. The test here leaves those further conditions open. It also leaves the underlying definition of a [normative system](systems.md) unchanged.

[The reimbursement order](time.md) · [Checked examples](../Normative/Dispatch.lean) · [Definitions and proofs](../Normative/Responsibility.lean) · [Further reading](../REFERENCES.md#information-causation-and-responsibility) · [Reading guide](README.md)
