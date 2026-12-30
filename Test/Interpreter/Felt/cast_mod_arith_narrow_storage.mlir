// RUN: not veir-interpret %s 2>&1 | filecheck %s
// RUN: CTREE_FAIL_CHECK

// A cast of a field element to a mod_arith type whose storage type does not hold the prime
// has no semantics: i30 does not hold 2013265921, and i31 is the narrowest width that does.
// CHECK:      error: failed to interpret operation
// CHECK-NEXT:     %m = "builtin.unrealized_conversion_cast"(%c)
// CTREE: error: failed to interpret
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> !mod_arith.int<2013265921 : i30>}> ({
    %c = "felt.const"() <{value = #felt<const 2 : <"babybear">> : !felt.type<"babybear">}>
        : () -> !felt.type<"babybear">
    %m = "builtin.unrealized_conversion_cast"(%c)
        : (!felt.type<"babybear">) -> !mod_arith.int<2013265921 : i30>
    "func.return"(%m) : (!mod_arith.int<2013265921 : i30>) -> ()
  }) : () -> ()
}) : () -> ()
