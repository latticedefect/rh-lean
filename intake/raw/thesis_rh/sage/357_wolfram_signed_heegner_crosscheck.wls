(* Independent Wolfram quadrature of the level-167 signed two-window test. *)
root = DirectoryName[$InputFileName];
thesis = DirectoryName[DirectoryName[root]];
census = Import[FileNameJoin[{thesis, "04_substrate", "sage", "_out",
    "216_golden_PQ_shell_sweep.json"}], "RawJSON"];
kohnen = Import[FileNameJoin[{thesis, "11_qm_brandt_arithmetic", "sage", "_out",
    "110_kohnen_coefficients_are_the_heegner_multipliers.json"}], "RawJSON"];
level = SelectFirst[census["rows"], #1["P"] == 167 &];
wave = level["golden_newform_orbits"][[1]]["wave"];
teeth = Select[wave, 1 < #1["q"] < 167 &];
If[Length[teeth] != 51, Print["wrong tooth count"]; Exit[1]];
ns = #1["q"] & /@ teeth;
ys = {(1 + Sqrt[5])/2, (1 - Sqrt[5])/2};
eigen = Table[ToExpression[teeth[[i]]["coefficient_in_y"]] /. y -> ys[[j]],
    {j, 1, 2}, {i, 1, Length[teeth]}];
signed = Table[(ToExpression[kohnen["c_0_to_400"][[16]]] +
      ToExpression[kohnen["c_0_to_400"][[21]]]) /. y -> ys[[j]],
    {j, 1, 2}];
If[! TrueQ[signed[[1]] == 1 - ys[[1]] && signed[[2]] == 1 - ys[[2]]],
  Print["wrong signed multipliers"]; Exit[1]];
primeBase[n_Integer] := FactorInteger[n][[1, 1]];
toothFactor = Sqrt[Log[primeBase[#1]]/Sqrt[#1]] & /@ ns;

phiKernel[z_?NumericQ] := Module[{u = Abs[z]},
  Sum[2 Pi^2 k^4 Exp[(9/2) u - Pi k^2 Exp[2 u]] -
      3 Pi k^2 Exp[(5/2) u - Pi k^2 Exp[2 u]], {k, 1, 12}]];
bump[z_?NumericQ, r_] := If[Abs[z] >= r, 0,
  Exp[1 - 1/(1 - (z/r)^2)]];
tooth[i_Integer, z_?NumericQ, r_] := Module[{u = Log[ns[[i]]]},
  toothFactor[[i]] Sqrt[phiKernel[z - u/2] phiKernel[z + u/2]]
    (bump[z + u/2, r] - bump[z - u/2, r])];
amplitude[j_Integer, z_?NumericQ, r_] :=
  Sum[eigen[[j, i]] tooth[i, z, r], {i, 1, Length[ns]}];
rho[z_?NumericQ] := 4 Cosh[z/2] phiKernel[z];
opts = {WorkingPrecision -> 30, PrecisionGoal -> 11, AccuracyGoal -> 11,
   MaxRecursion -> 7};
integrateEven[fun_] := 2 NIntegrate[fun[z], {z, 0, 4}, Evaluate[Sequence @@ opts]];

rows = Table[Module[{m1, m2, var, energies},
    m1 = integrateEven[Function[z, rho[z] bump[z, r]]];
    m2 = integrateEven[Function[z, rho[z] bump[z, r]^2]];
    var = m2 - m1^2;
    energies = Table[signed[[j]]^2
        integrateEven[Function[z, amplitude[j, z, r]^2]], {j, 1, 2}];
    <|"radius" -> r, "variance" -> var,
      "signedPlaceEnergies" -> energies|>], {r, {7/10, 6/5}}];
targetRatio = rows[[1]]["variance"]/rows[[2]]["variance"];
placeRatios = rows[[1]]["signedPlaceEnergies"]/
  rows[[2]]["signedPlaceEnergies"];
decimal[x_] := ToString[NumberForm[N[x, 16], {Infinity, 12}], OutputForm];
result = <|"level" -> 167, "teeth" -> Length[teeth],
  "varianceRatio" -> decimal[targetRatio],
  "signedPlaceEnergyRatios" ->
    (decimal /@ placeRatios),
  "positiveScaleTest" -> TrueQ[targetRatio < Min[placeRatios]],
  "status" -> "independent numerical quadrature, not interval certified"|>;
out = FileNameJoin[{root, "_out", "357_wolfram_signed_heegner_crosscheck.json"}];
Export[out, result, "RawJSON"];
Print[result];
