# Normative metatheory

We use the Lean 4 proof assistant to formalize **normative systems** such as legal systems, moral codes and conventions. These systems govern what people may or must do and who has the power to change those obligations.

A **theory** makes assumptions about how a system works. Each system satisfying those assumptions is a **model** of the theory. A conclusion follows from the theory if it holds in every model. Our **metatheory** compares theories and proves when different rules give the same permissions, what decisions reveal about the rules and when people can comply with them given limited information.

[Mathematical introduction](theory/README.md) · [Lean proofs and build instructions](Normative/README.md) · [Worked example across the chapters](theory/connections.md)

## What a system specifies

An actor chooses an **act** from a **menu** of available options. A **frame** specifies the possible transitions from one situation to another when an event occurs. Issuing a ruling, for example, is an act for the judge and an event that can create a duty for someone else.

A **standard** can impose a duty, recommend an act or grant a power. A [system](Normative/System.lean#L16-L28) on a frame specifies four things.

| Concept | What the system specifies | Example from a club's rules |
|---|---|---|
| **Standards in force** | Which duties, recommendations and grants of power apply in each situation | A Friday deadline for rosters, a recommendation to file by Thursday and a grant of authority to the secretary |
| **Value** | How each actor's options rank, allowing ties and incomparable acts | Filing on Thursday ranks above filing on Friday |
| **Guidance** | Which acts the actor may choose from each menu, possibly none | Both Thursday and Friday are permitted |
| **Recognition** | Which possible transitions the system accepts or rejects | The secretary's acceptance of a late roster counts as registration |

Value and guidance together describe **conduct**.

**Inertia** is a condition on transitions. If the system rejects a transition, the same standards are in force before and after it. A vote that adds a new filing requirement must therefore have counted. A vote to keep the existing rules can count too.

## Preference, permission and power

A team filing on Saturday violates the deadline. The secretary still has the **power** to make the players eligible by registering the roster. Even the person exercising a power can act impermissibly. In a [Lean example](Normative/Examples.lean#L74-L84), a judge's forbidden ruling settles the issue and creates a duty.

The general definition leaves open how standards determine conduct and recognition. A [`Kind`](Normative/System.lean#L30-L39) restricts which standards can be in force. It supplies two rules, one for conduct and one for recognition. Each uses the standards in force and specified facts about the situation or event.

One such kind, a [`Scheme`](Normative/Scheme.lean), uses the standards in force in three ways.

- An act **ranks** at least as high as another exactly when it meets every standard the other meets.
- An available act is **permitted** exactly when it meets every mandatory standard. This is why Friday is permitted even though Thursday is preferred.
- A possible transition is **recognized** exactly when at least one grant of authority in force before the event covers it.

## Two rules for deriving permissions

Hold the ranking fixed, with Thursday above Friday and Friday above Saturday. Compare the scheme's compliance rule with a rule requiring the best available option.

| Days available to the team | Compliance with the deadline | Best available option |
|---|---|---|
| Friday | Friday | Friday |
| Thursday and Friday | Thursday or Friday | Thursday |
| Saturday | No permitted option | Saturday |

The [representation theorem](Normative/Scheme.lean#L124-L136) characterizes the rankings and permissions a scheme can produce. If we may choose the standards and their meanings freely, two conditions are necessary and sufficient for each actor in each situation.

1. **Independence of the menu.** An act's permission is the same on every menu containing it.
2. **Positivity.** Every act ranked at least as high as a permitted act is also permitted.

The deadline rule passes both tests. Requiring the best option fails the first because adding Thursday removes permission to file on Friday. [Chapter 1](theory/systems.md#joint-representation-of-rankings-permissions-and-recognition) proves that when both tests pass, we can also reproduce any specified pattern of recognition.

## What partial information determines

An **explanation** is a model that fits the observations. A fact is **identified** if at least one explanation exists and all explanations agree on it.

Suppose the club owes one bus to one of two teams. The register identifies the amount due but leaves open which team holds the **claim** to the bus. A voucher redeemable by either team works in both cases. A reservation in one team's name works in only one.

A [policy](Normative/Channel.lean) assigns an act to each report. It succeeds exactly when the act chosen for each report works in every situation that could have produced it. [What a register must remember](theory/connections.md) shows how the identity of claims affects the cost of such a policy.

## The mathematics and the Lean proofs

The [four chapters](theory/README.md) give the assumptions and arguments. The [Lean library](Normative/README.md) contains machine-checked proofs of selected results.

1. [Systems and their origins](theory/systems.md) compares accounts of how duties arise through practice, moral commitments and exercises of authority.
2. [Evidence, rulings and discharge](theory/cases.md) distinguishes what the evidence warrants from what a ruling establishes. It also models how performance or release can end a duty.
3. [The identity of claims](theory/recovery.md) uses counts to bound how many claims present in one record can be absent from another. The bounds are sharp when the records include the empty record and adding evidence preserves established claims.
4. [The adequacy of a representation](theory/realization.md) studies what a summary preserves. For a [fixed scheme](theory/realization.md#existence-and-uniqueness-from-partial-observations), if the recorded tests admit any explanation, they admit a greatest one. At each situation it includes every standard that could be in force in any explanation.

Case studies cover [compliance and alignment](theory/alignment.md), [responsibility for a missed inquiry](theory/responsibility.md) and [obligations over time](theory/time.md).

## From the literature to Lean

- [Van Benthem, Grossi and Liu](https://doi.org/10.1111/theo.12028) compare alternatives by the properties they satisfy. Our [ranking](Normative/Guidance.lean#L236-L246) makes acts incomparable when each meets a standard the other misses.
- [Hansson](https://doi.org/10.1023/A:1004233913104) calls the extension of permission to equally good or better acts *positivity*. The [Lean definition](Normative/Guidance.lean#L50-L53) combines positivity with independence of the menu.
- [Jones and Sergot](https://www.doc.ic.ac.uk/~mjs/publications/InstitPower.pdf) distinguish power from permission to exercise it. The [hearing model](Normative/Hearing.lean) gives separate rules for the verdict the judge may issue and the effect of the verdict actually issued.

See the [reading list](REFERENCES.md), [research notes](research/README.md), [Horton's rescue problem](research/ethics.md#the-cost-of-a-rescue), [open problems](research/README.md#open-problems) and [experiment with anonymous definitions](experiment/README.md).

The project grew out of work on [a language for expressing rules](https://github.com/formal-law/hereby). The models here are independent of that language. Applying a result to a particular dispute requires an account of which rules apply, how to interpret them and which facts are established.

[Discussions](https://github.com/formal-law/normative-metatheory/discussions) · [Contributing](CONTRIBUTING.md) · [Corrections](https://github.com/formal-law/normative-metatheory/issues/new/choose)
