# Research notes

The [four chapters](../theory/README.md) study one family of models in detail. These notes vary the assumptions. Each note states the features held fixed across the comparison, the observations available to an investigator and the changes the investigator may make.

For example, a ranking can be known in advance, in which case we can test whether a rule selects the highest ranked options. If the ranking is hidden, the same choices might be consistent with several rankings. The [comparison of observable implications](expressiveness.md#projection-onto-selected-observations) gives results of this kind across several theories.

[Introduction](../theory/README.md) · [References](../REFERENCES.md) · [Proof guide](../Normative/README.md) · [Discuss a model](https://github.com/formal-law/normative-metatheory/discussions)

[What a register must remember](../theory/connections.md) connects the results on origins, claim identity, choice and auditing. The [priority tests](../theory/connections.md#when-priority-rules-can-replace-information) show why a separate ranking for each explanation and a single ranking across explanations can require very different information.

## Systems and their origins

The models in [chapter 1](../theory/systems.md) differ in the sources of their standards, the choices they permit and the way standards enter or leave force.

| Subject | Research notes |
|---|---|
| Sources of legal authority | [Kinds and dependence on inputs](kinds.md) · [Public institutions, custom and legal origins](law.md) · [Moral impact with limited inputs](law.md#when-moral-assessment-has-limited-inputs) |
| Preference and permission | [Choice on menus](models.md) · [Rankings from violations](violations.md) |
| Alignment between systems | [Compliance and alignment](../theory/alignment.md) · [Information needed to choose and to audit](alignment.md) |
| Objects of moral assessment | [Acts, codes and character](ethics.md) · [Plans, policies and feasibility](plans.md) |
| Conventions and collective conduct | [Practice and acceptance](practice.md) · [Joint guidance and equilibria](comparison.md) |
| Obedience and the exercise of power | [Reasons for action and obedience](authority.md) · [Power, amendment and finality](institutions.md) |
| Inference from observed conduct | [Hidden standards and transmission of authority](force.md) · [Observed changes in authorization](force.md#when-authorized-histories-differ) · [Hidden recognition](recognition.md) · [Observable implications of theories](expressiveness.md) |

## People, institutions and information

[Chapter 2](../theory/cases.md) takes the parties, the admitted record and the official's role as given. These notes vary those inputs. The same person can witness an event and judge the matter. The assignment of those roles, the rules governing that assignment and the admissibility of personal observations can vary independently.

| Subject | Research notes |
|---|---|
| Representation and conflicts of role | [Persons and offices](roles.md) · [Participation and disqualification](participation.md) |
| Collective agency | [Organizations and collective acts](organizations.md) · [Institutional functions and repair](implementation.md) |
| Testimony and admissibility | [Communication](communication.md) · [Evidence, proof and adjudication](adjudication.md) |
| Information available to an actor | [Belief and common knowledge](belief.md) · [Memory and decision capacity](capacity.md) |
| Investigation and prediction | [Inquiry and foresight](inquiry.md) · [Behavior and social reproduction](causes.md) |
| Transmission across time | [Channels and guarantees](communication.md#channels-and-guarantees) · [Messages to a later self](capacity.md#messages-to-a-later-self) |
| Prevention and responsibility | [Matching outcomes across interventions](causes.md#matching-outcomes-across-interventions) · [Responsibility for a missed inquiry](../theory/responsibility.md) |
| Instruments and records | [Documents, meaning and control](documents.md) |

## Cases and recovery

[Chapters 2](../theory/cases.md) and [3](../theory/recovery.md) follow identified claims through one model of a hearing. Each note below changes what is supplied or what can be observed.

| Subject | Research note |
|---|---|
| Evidence and conflict | [Grounds, priorities and withdrawals](support.md) |
| Interpretation across provisions | [Joint readings and marginal probabilities](readings.md) |
| Performance and discharge | [Credit, shortfall and timing](performance.md) |
| Obligations over time | [Deadlines and eventual payment](../theory/time.md) · [Requirements on families of histories](hyperproperties.md) |
| Information needed for a decision | [Substitution and correlations](composition.md) · [Named reservations and overlapping reports](reservations.md) |
| Identification of claims | [Evidence rules, untested records and simultaneous bounds](identification.md) · [Minimum collections of tests](observations.md) · [Fractional and whole claims](ordered.md) |

## Comparing representations

[Chapter 4](../theory/realization.md) fixes the questions a representation must answer. The [desk example](../theory/realization.md#overlapping-reports) separates recovering a fact from choosing an act. Three variations matter when someone acts on a representation.

- [Recognition and paths](interfaces.md#separating-recognized-and-rejected-outcomes) asks when the same balance needs two distinct successor states and when a set of complete histories suffices.
- [Simplifying reports](inquiry.md#simplification-of-reports) compares optimal adaptive inquiries, including a failure when a request can be unavailable.
- [Changing the possibilities](belief.md#knowledge-under-restrictions-on-the-record) tests whether narrowing the file silently changes what a person knows.

## Shared mathematics

- [What else follows from the proofs?](proofs.md) traces six results to reusable proof steps and gives five further statements to formalize.
- [Constructions](constructions.md) gives the common calculations for dependence on a view, joint choice, generation, comparison and update.
- [Interfaces](interfaces.md) asks which data must cross between two descriptions or survive into the future.
- [Order theory](information.md) treats the fragment closed under arbitrary unions and intersections. The restrictions matter when a rule needs two inputs jointly.

<a name="questions-within-scope"></a>

## Open problems

**Observation costs.** With known total demand and unrestricted profiles the [minimum fixed collection](observations.md#exact-minimum-for-unrestricted-profiles) is unique. [Adaptive testing](observations.md#choosing-the-next-test-from-earlier-answers) has linear cost at fixed positive demand and saves nothing at sufficiently high demand. What is the exact worst-case cost between these regimes? For two units, no releases and $i\ge 3$ items, are $2i-1$ tests always necessary?

**Ordered records.** The [finite criterion](ordered.md#a-finite-criterion-with-no-bound-on-the-data) decides when fractional feasibility suffices for all integral data given an order and a set of comparisons. [Separating the records into pieces](ordered.md#a-separator-that-preserves-the-answer-in-both-directions) can reduce that test. [Comparisons sharing one endpoint](identification.md#partial-losses-into-one-target) always admit rounding. We still lack a structural classification like [Sullivant's minor criterion](identification.md#the-exact-graph-criterion-for-incomparable-records) for incomparable records.

**The cost of hidden recognition.** The [decision procedure](recognition.md) constructs a charter when possible. The [inspection bound](recognition.md#counting-extra-silent-standards) is sharp for a family with variable recognition, while the [delay example](force.md#the-cost-of-delaying-a-duty) counts the standards needed to carry information through repeated steps. How can one combine the constraints from several inspections when the same standards have to transmit information between them?
