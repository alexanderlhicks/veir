// RUN: not veir-interpret %s 2>&1 | filecheck %s
// RUN: CTREE_FAIL_CHECK

// A cast to the unnamed field has no semantics: its prime is not known.
// CHECK:      error: failed to interpret operation
// CHECK-NEXT:     %f = "builtin.unrealized_conversion_cast"(%m)
// CHECK-SAME:         : (!mod_arith.int<17 : i32>) -> !felt.type
// CTREE: error: failed to interpret
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> !felt.type}> ({
    %m = "mod_arith.constant"() <{ "value" = 3 : i32 }> : () -> !mod_arith.int<17 : i32>
    %f = "builtin.unrealized_conversion_cast"(%m) : (!mod_arith.int<17 : i32>) -> !felt.type
    "func.return"(%f) : (!felt.type) -> ()
  }) : () -> ()
}) : () -> ()
