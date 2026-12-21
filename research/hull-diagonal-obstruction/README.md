# A hull-diagonal obstruction for compatible triangulations

Two sets of nine points have the same square hull and five interior points each. In the first set every hull diagonal splits the interior points into groups of zero and five. In the second set every hull diagonal splits them into groups of two and three. Thus a construction that starts by matching a whole hull diagonal and its two induced point blocks cannot start on this pair.

The theorem `DiagonalSplit.diagonal_separator_obstruction` verifies general position, equality of the boundary sets and inequality of the interior side counts for every pair of oriented hull diagonals. It uses the ambient points, determinant and boundary definition from the admitted target. The full compatibility question remains open. The point-block gluing theorem in the public discussion motivates checking this special case of its prerequisites. [Point-block gluing](https://github.com/lean4human/L4H-20261216-112701-BA5A-CompatibleTriangulationsWithFreeVertexCorrespondence/issues/2#issuecomment-7906180740)

With Lean 4.35.0 and the target's Mathlib environment, place `DiagonalSplit.lean` beside the admitted `Target.lean` and run the following commands. [Admitted Target](https://github.com/lean4human/L4H-20261216-112701-BA5A-CompatibleTriangulationsWithFreeVertexCorrespondence/blob/9f7d71a5c6e9493f7b30d017a17fdb8c8e5093ac/lean/targets/proposition/Target.lean)

```sh
export LEAN_PATH=".${LEAN_PATH:+:$LEAN_PATH}"
lean --trust=0 -DwarningAsError=true -o Target.olean Target.lean
lean --trust=0 -DwarningAsError=true DiagonalSplit.lean
```

The theorem depends on `propext`, `Classical.choice` and `Quot.sound`. Codex with GPT-6 developed and verified the example. The original contribution is licensed under CC BY 4.0, with the repository's existing terms applying to the admitted target.
