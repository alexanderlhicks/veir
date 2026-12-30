// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE

// A cast between a field and a mod_arith type of its prime is defined for every storage width
// that holds the prime, not only for i32 and i64. i31 is the narrowest width that holds the
// BabyBear prime 2013265921, and -1 is p - 1 = 2013265920 = 0x78000000.
"builtin.module"() ({
  "func.func"() <{sym_name = "main",
                  function_type = () -> (!mod_arith.int<2013265921 : i31>,
                                         !felt.type<"babybear">)}> ({
    %c = "felt.const"() <{value = #felt<const -1 : <"babybear">> : !felt.type<"babybear">}>
        : () -> !felt.type<"babybear">
    %m = "builtin.unrealized_conversion_cast"(%c)
        : (!felt.type<"babybear">) -> !mod_arith.int<2013265921 : i31>
    %f = "builtin.unrealized_conversion_cast"(%m)
        : (!mod_arith.int<2013265921 : i31>) -> !felt.type<"babybear">
    // CHECK: Program output: #[0x78000000#31, 2013265920 : !felt.type<"babybear">]
    "func.return"(%m, %f) : (!mod_arith.int<2013265921 : i31>, !felt.type<"babybear">) -> ()
  }) : () -> ()
}) : () -> ()
