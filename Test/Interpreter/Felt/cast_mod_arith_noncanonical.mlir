// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE

// A cast to a field is undefined behavior on an integer that is not below the prime. The
// integer is the BabyBear prime 2013265921 itself, a value of the mod_arith type of the larger
// modulus 2147483647.
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> !felt.type<"babybear">}> ({
    %m = "mod_arith.constant"() <{ "value" = 2013265921 : i32 }>
        : () -> !mod_arith.int<2147483647 : i32>
    %f = "builtin.unrealized_conversion_cast"(%m)
        : (!mod_arith.int<2147483647 : i32>) -> !felt.type<"babybear">
    "func.return"(%f) : (!felt.type<"babybear">) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Undefined behavior
