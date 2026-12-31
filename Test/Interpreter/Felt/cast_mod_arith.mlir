// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE

// A cast between a field and the mod_arith type of its prime keeps the canonical
// representative in both directions, and the storage integer is read as unsigned. In Goldilocks,
// -1 is p - 1 = 18446744069414584320 = 0xffffffff00000000, which is above 2^63.
"builtin.module"() ({
  "func.func"() <{sym_name = "main",
                  function_type = () -> (!mod_arith.int<18446744069414584321 : i64>,
                                         !felt.type<"goldilocks">)}> ({
    %c = "felt.const"() <{value = #felt<const -1 : <"goldilocks">> : !felt.type<"goldilocks">}>
        : () -> !felt.type<"goldilocks">
    %m = "builtin.unrealized_conversion_cast"(%c)
        : (!felt.type<"goldilocks">) -> !mod_arith.int<18446744069414584321 : i64>
    %f = "builtin.unrealized_conversion_cast"(%m)
        : (!mod_arith.int<18446744069414584321 : i64>) -> !felt.type<"goldilocks">
    // CHECK: Program output: #[0xffffffff00000000#64,
    // CHECK-SAME: 18446744069414584320 : !felt.type<"goldilocks">]
    "func.return"(%m, %f)
        : (!mod_arith.int<18446744069414584321 : i64>, !felt.type<"goldilocks">) -> ()
  }) : () -> ()
}) : () -> ()
