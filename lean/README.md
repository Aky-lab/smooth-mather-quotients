# Sampled paths and nested tests

Lean 4.30.0 and Mathlib c5ea00351c28e24afc9f0f84379aa41082b1188f are pinned. From this directory run

~~~sh
lake update
lake exe cache get
lake build
lake env lean Checks.lean
~~~

## Coverage

- Sections 3 and 7. Charge through Escape develop cost accounting for sampled paths. Barrier.long_barrier takes the flatness estimate, polynomial windows and the Samples hypotheses as inputs. Inspect Scales and ArcBarrier for the numerical specialization.
- Sections 4 and 7. Operations through Phrase handle valid tests, nesting and replay errors. Barrier.phrase_test assumes AddressGeometry, the shape, bounds, guards and the one-step error. It returns a nearby point of the arc.

Checks.lean imports both branches and prints the axiom dependencies of the terminal results. The geometric construction, realization of the schedule by a smooth flow, passage from continuous action to these discrete hypotheses, recurrence and classification are outside this development.
