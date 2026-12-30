// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE

// A cast between a field and the mod_arith type of its prime does not depend on the signedness
// of the storage type. The test uses si32 for KoalaBear and ui32 for Mersenne31, and -1 is p - 1
// in both. A plain i32 below the BabyBear prime casts to the field element of the same value.
"builtin.module"() ({
  "func.func"() <{sym_name = "main",
                  function_type = () -> (!mod_arith.int<2130706433 : si32>,
                                         !felt.type<"koalabear">,
                                         !mod_arith.int<2147483647 : ui32>,
                                         !felt.type<"mersenne31">, !felt.type<"babybear">)}> ({
    %k = "felt.const"() <{value = #felt<const -1 : <"koalabear">> : !felt.type<"koalabear">}>
        : () -> !felt.type<"koalabear">
    %km = "builtin.unrealized_conversion_cast"(%k)
        : (!felt.type<"koalabear">) -> !mod_arith.int<2130706433 : si32>
    %kf = "builtin.unrealized_conversion_cast"(%km)
        : (!mod_arith.int<2130706433 : si32>) -> !felt.type<"koalabear">
    %m = "felt.const"() <{value = #felt<const -1 : <"mersenne31">> : !felt.type<"mersenne31">}>
        : () -> !felt.type<"mersenne31">
    %mm = "builtin.unrealized_conversion_cast"(%m)
        : (!felt.type<"mersenne31">) -> !mod_arith.int<2147483647 : ui32>
    %mf = "builtin.unrealized_conversion_cast"(%mm)
        : (!mod_arith.int<2147483647 : ui32>) -> !felt.type<"mersenne31">
    %i = "arith.constant"() <{value = 2013265920 : i32}> : () -> i32
    %b = "builtin.unrealized_conversion_cast"(%i) : (i32) -> !felt.type<"babybear">
    // CHECK: Program output: #[0x7f000000#32, 2130706432 : !felt.type<"koalabear">,
    // CHECK-SAME: 0x7ffffffe#32, 2147483646 : !felt.type<"mersenne31">,
    // CHECK-SAME: 2013265920 : !felt.type<"babybear">]
    "func.return"(%km, %kf, %mm, %mf, %b)
        : (!mod_arith.int<2130706433 : si32>, !felt.type<"koalabear">,
           !mod_arith.int<2147483647 : ui32>, !felt.type<"mersenne31">, !felt.type<"babybear">)
        -> ()
  }) : () -> ()
}) : () -> ()
