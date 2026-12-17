# An introduction to normative systems

A letter signed by a club secretary promises a bus for a visiting team. The minutes of a meeting also mention the promise. The team later asks a panel to enforce it. The panel has to decide whether the club owes the team a bus, and the club needs to know what will satisfy the decision.

The two documents could record a single promise. They could also express separate commitments with identical terms. The difference matters throughout the case. It affects the interpretation of the evidence, the consequences of the ruling and the information a register of obligations must retain.

## 1. Standards and the source of a duty

Suppose the secretary signed the letter on Monday and the committee entered its approval in the minutes on Wednesday. Under one set of club rules the secretary can bind the club by signing. Under another, a commitment takes effect only upon approval by the committee.

By Thursday both accounts give the same answer. The club owes the team a bus. On Tuesday they disagree. They also disagree about what the club would owe if the committee had withheld its approval. A register that records only Thursday's obligations gives us no basis for choosing between these accounts.

A standard is **in force** at a given time if it then applies as part of the system. The secretary's authority to make a commitment and the club's resulting duty are both standards in this sense. One determines the effect of signing. The other governs the provision of transport.

[Chapter 1](systems.md) formalizes the distinction between the source of a standard and the conduct it requires. It also considers systems in which standards arise through common practice.

## 2. Evidence and the effects of a ruling

Suppose the secretary lacked authority and the committee declined to approve the booking. An early draft of the minutes mistakenly records approval. It is the only copy before the panel. Under a procedure that accepts an apparently authentic copy in the absence of contrary evidence, the panel may be warranted in finding that the club undertook to supply the bus.

The finding is false under either account above. Its effect depends on a further rule.

- A **declaratory** ruling records the panel's finding and leaves the prior duties unchanged. In this case the club still has no duty to provide the bus.
- A **constitutive** ruling can itself impose the duty. In this case the club must provide the bus from the time the order takes effect.

The same document can therefore support a warranted finding about the past and help bring about a new obligation for the future. [Chapter 2](cases.md) describes the evidence available to a decision maker, the rule for reaching a finding and the effect of issuing it.

## 3. The identity of an obligation

Suppose now that the secretary signed the letter and the committee approved the booking. We have an accurate record of each act. Only the claims recorded in these two documents are in dispute. Assume that each document alone establishes one claim and that adding evidence preserves every established claim. Each claim requires one bus, and a bus can be credited to only one claim.

| Documents admitted | Two records of one claim | Two distinct claims |
|---|---|---|
| Letter alone | 1 bus | 1 bus |
| Minutes alone | 1 bus | 1 bus |
| Both together | 1 bus | 2 buses |

The last row distinguishes the accounts because the earlier claims persist and credit is exclusive. If a single bus could satisfy two claims, the last row could read 1 in both columns. The inference about identity depends as much on the rule for crediting performance as it does on the documents.

A second kind of evidence comes from **release**. A release ends a claim by an authorized act. Suppose the team can release the club from the promise in the letter. If the duty recorded in the minutes survives that release, the two duties are distinct. This test requires independent information about the scope of the release.

[Chapter 3](recovery.md) develops these arguments for many claims. In some cases the available records determine exactly which claims persist. In others the best possible answer is a range.

## 4. The adequacy of a register

Consider a register with a single entry, “One bus due.” This is enough to tell the club how many buses to hire. Now suppose the entry could refer to either of two claims and the team can release only the first. After the team exercises that power, the amount due could be zero or one. The clerk cannot update the register from its previous entry and the notice of release alone.

This example gives a general test for a summary. If two situations have the same description, every answer the summary is meant to supply must agree in those situations. If it must also support updates, we have to compare what happens after the relevant events. [Chapter 4](realization.md) extends the test to events with several possible outcomes and to decisions made with incomplete information.

## Case studies in responsibility and performance

[Compliance and alignment](alignment.md) starts with a team whose filing service has met every deadline. It compares the acts taken with the rule used to choose them. The dispatch office faces a related problem when it sets priorities before it knows which vehicles will be available.

The bus goes to the wrong gate. [Responsibility for a missed inquiry](responsibility.md) follows the dispatcher from a morning opportunity to call the team to the moment of dispatch. It examines the difference between a missed call, a forgotten reply and a late answer.

The team hires a taxi. The panel orders the club to reimburse the fare. [Obligations over time](time.md) compares two orders, one with a deadline and one without. [Requirements on families of histories](../research/hyperproperties.md) then examines promises about the handling of all such claims.

## How the results fit together

[What a register must remember](connections.md) follows the treasurer's decision across the four chapters and the case studies. It shows when identifying claims is equivalent to being able to set priorities without seeing the file. It also asks when a single rule can work across all explanations of the evidence.

## Notation and terminology

The first chapter uses a **frame** to specify the situations, the actors, the acts they can perform and the possible events. Different systems can be compared on the same frame.

| Symbol | Meaning |
|---|---|
| $s,t$ | A situation before an event and a possible situation afterward |
| $a$ and $X_a$ | An actor and the set of acts available to that actor in principle |
| $V(s)$ | The standards in force, including grants of authority |
| $xRy$ | Act $x$ is at least as good as act $y$ at the situation under discussion |
| $C(s,a,\mathcal X)$ | The acts permitted to $a$ among the options in the menu $\mathcal X$ |
| $U(s,e)$ | The possible results of event $e$ |
| $T(s,e)$ | The results at which the system recognizes the event |

A **preorder** is a comparison that is reflexive and transitive. Every act ranks at least as high as itself. If $x$ ranks at least as high as $y$ and $y$ at least as high as $z$, then $x$ ranks at least as high as $z$. Two distinct acts can be tied, meaning that each ranks at least as high as the other. They can also be incomparable, meaning that neither comparison holds.

A **system** records which standards are in force, how acts compare, which choices are permitted and which events count. A **kind** specifies rules for generating these observations from the standards and the facts those rules may use. The **scheme** studied in chapters 1 and 4 is one particular kind. It compares acts by their violations, requires compliance with mandatory standards and recognizes an event when a grant of authority covers it.

An **observation** is a feature selected for comparison. In a particular investigation some observations may be unavailable. A feature is **identified** by the available information if every explanation consistent with that information gives it the same value. We first establish that at least one such explanation exists.

[Chapter 1](systems.md) · [References](../REFERENCES.md) · [Project home](../README.md)
