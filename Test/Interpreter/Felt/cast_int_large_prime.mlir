// RUN: not veir-interpret %s 2>&1 | filecheck %s
// RUN: CTREE_FAIL_CHECK

// A cast of an integer to a field whose prime is not below 2^64 has no semantics, even for a
// value below the prime. BN254 has a 254-bit prime.
// CHECK:      error: failed to interpret operation
// CHECK-NEXT:     %f = "builtin.unrealized_conversion_cast"(%c) : (i8) -> !felt.type<"bn254">
// CTREE: error: failed to interpret
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> !felt.type<"bn254">}> ({
    %c = "arith.constant"() <{value = 7 : i8}> : () -> i8
    %f = "builtin.unrealized_conversion_cast"(%c) : (i8) -> !felt.type<"bn254">
    "func.return"(%f) : (!felt.type<"bn254">) -> ()
  }) : () -> ()
}) : () -> ()
