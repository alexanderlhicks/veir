// RUN: not veir-interpret %s 2>&1 | filecheck %s
// RUN: CTREE_FAIL_CHECK

// A cast of an element of a field whose prime is not below 2^64 to mod_arith has no semantics,
// even to a mod_arith type of that prime whose storage type holds it. BN254 has a 254-bit prime.
// CHECK:      error: failed to interpret operation
// CHECK-NEXT:     %m = "builtin.unrealized_conversion_cast"(%c)
// CTREE: error: failed to interpret
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> !mod_arith.int<
      21888242871839275222246405745257275088548364400416034343698204186575808495617 : i256>}> ({
    %c = "felt.const"() <{value = #felt<const 1 : <"bn254">> : !felt.type<"bn254">}>
        : () -> !felt.type<"bn254">
    %m = "builtin.unrealized_conversion_cast"(%c) : (!felt.type<"bn254">) -> !mod_arith.int<
        21888242871839275222246405745257275088548364400416034343698204186575808495617 : i256>
    "func.return"(%m) : (!mod_arith.int<
        21888242871839275222246405745257275088548364400416034343698204186575808495617 : i256>) -> ()
  }) : () -> ()
}) : () -> ()
