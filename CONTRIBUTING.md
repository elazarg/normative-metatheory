# Contributing to the research

You can contribute without knowing Lean. A question about an example, an overlooked source, or a case where two ideas come apart is often the most useful starting point.

## Examples and counterexamples

A small example is often enough to distinguish two rules. In the [filing example](README.md#preference-permission-and-power), both rules permit Friday when it is the only option. When Thursday also becomes available, the deadline still permits Friday but the rule requiring the best available option excludes it.

In [Discussions](https://github.com/formal-law/normative-metatheory/discussions), tell us what stays fixed, what you changed, and which answer you expected to change. If you are still working out the example, bring the part you have. Please use invented or anonymized cases.

## Corrections and proposals

- For an error in a proof or example, [open an issue](https://github.com/formal-law/normative-metatheory/issues/new/choose) with the passage or theorem name. Include the first step that seems to fail.
- For a reference, identify the author, work and relevant passage. A sentence on how it changes the model helps readers follow the connection.
- For an edit, explain the question in ordinary English before adding notation. Keep alternative assumptions in [research](research/README.md). The [chapters](theory/README.md) should make clear which assumptions a result uses.
- For a Lean change, [build the library](Normative/README.md) and name the mathematical statement it checks. Mention any changes to imports or assumptions in the pull request.

## Citing a result

Cite the chapter or research note, the section heading, and the revision you read. For a formal result include the Lean declaration, for example `Normative.Scheme.free_iff`. On a file page press `y` to get a link to that revision. The notes are evolving research and may change after discussion.
