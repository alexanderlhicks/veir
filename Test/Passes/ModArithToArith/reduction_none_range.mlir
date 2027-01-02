// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s --print-op-generic -p='mod-arith-to-arith,coerce-mod-arith-function-boundaries,reconcile-cast' | veir-interpret | filecheck %s --check-prefix=NONE

// A binary operation (add, sub, mul) with reduction = "none" is lowered without a reduction. Its
// lowered value is the unreduced result when that result fits i8. An unreduced result that does
// not fit i8 gives poison, because the truncation to i8 has nuw. The lowered value equals the
// interpreted value of the mod_arith operation exactly when the unreduced result lies below the
// modulus q = 251. mod_arith.constant reduces its value modulo q whatever the attribute.
// The first run interprets the mod_arith program, the second interprets its lowering. The NONE
// line records where the lowering differs from the source outside the range.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>)}> ({
    %zero = "mod_arith.constant"() <{"value" = 0 : i8}> : () -> !mod_arith.int<251 : i8>
    %one = "mod_arith.constant"() <{"value" = 1 : i8}> : () -> !mod_arith.int<251 : i8>
    %two = "mod_arith.constant"() <{"value" = 2 : i8}> : () -> !mod_arith.int<251 : i8>
    %c16 = "mod_arith.constant"() <{"value" = 16 : i8}> : () -> !mod_arith.int<251 : i8>
    %c100 = "mod_arith.constant"() <{"value" = 100 : i8}> : () -> !mod_arith.int<251 : i8>
    %c125 = "mod_arith.constant"() <{"value" = 125 : i8}> : () -> !mod_arith.int<251 : i8>
    %c126 = "mod_arith.constant"() <{"value" = 126 : i8}> : () -> !mod_arith.int<251 : i8>
    %c150 = "mod_arith.constant"() <{"value" = 150 : i8}> : () -> !mod_arith.int<251 : i8>
    %max = "mod_arith.constant"() <{"value" = 250 : i8}> : () -> !mod_arith.int<251 : i8>
    // The constant 255 with reduction = "none" still reduces to 4 in both runs.
    %c255 = "mod_arith.constant"() <{"value" = 255 : i8}> {"reduction" = "none"} : () -> !mod_arith.int<251 : i8>
    // In range, 100 + 150 gives 250 and (0 + 251) - 250 gives 1.
    %add_in = "mod_arith.add"(%c100, %c150) {"reduction" = "none"} : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    %sub_in = "mod_arith.sub"(%zero, %max) {"reduction" = "none"} : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    // Out of range, 250 + 1 and (1 + 251) - 1 give 251, and 250 + 2 gives 252.
    // 250 + 250 = 500 does not fit i8, and the truncation with nuw gives poison.
    %add_q = "mod_arith.add"(%max, %one) {"reduction" = "none"} : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    %add_above = "mod_arith.add"(%max, %two) {"reduction" = "none"} : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    %add_out = "mod_arith.add"(%max, %max) {"reduction" = "none"} : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    %sub_out = "mod_arith.sub"(%one, %one) {"reduction" = "none"} : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    // In range, 0 * 250 gives 0 and 2 * 125 gives 250.
    %mul_zero = "mod_arith.mul"(%zero, %max) {"reduction" = "none"} : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    %mul_in = "mod_arith.mul"(%two, %c125) {"reduction" = "none"} : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    // Out of range, 2 * 126 gives 252. 16 * 16 = 256 and 250 * 250 = 62500 do not fit i8, and the
    // truncation with nuw gives poison. Modulo 251 the three products are 1, 5 and 1.
    %mul_above = "mod_arith.mul"(%two, %c126) {"reduction" = "none"} : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    %mul_wide = "mod_arith.mul"(%c16, %c16) {"reduction" = "none"} : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    %mul_out = "mod_arith.mul"(%max, %max) {"reduction" = "none"} : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    "func.return"(%add_in, %sub_in, %add_q, %add_above, %add_out, %sub_out, %c255, %mul_zero, %mul_in, %mul_above, %mul_wide, %mul_out) : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0xfa#8, 0x01#8, 0x00#8, 0x01#8, 0xf9#8, 0x00#8, 0x04#8, 0x00#8, 0xfa#8, 0x01#8, 0x05#8, 0x01#8]
// NONE:  Program output: #[0xfa#8, 0x01#8, 0xfb#8, 0xfc#8, poison, 0xfb#8, 0x04#8, 0x00#8, 0xfa#8, 0xfc#8, poison, poison]
