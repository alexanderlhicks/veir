// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s --print-op-generic -p='mod-arith-to-arith,coerce-mod-arith-function-boundaries,reconcile-cast' | veir-interpret | filecheck %s
// RUN: veir-opt %s --print-op-generic -p='mod-arith-to-arith{barrett},coerce-mod-arith-function-boundaries,reconcile-cast' | veir-interpret | filecheck %s
// RUN: veir-opt %s --print-op-generic -p='mod-arith-to-arith{pow2-width},coerce-mod-arith-function-boundaries{pow2-width},reconcile-cast' | veir-interpret | filecheck %s
// RUN: veir-opt %s --print-op-generic -p='mod-arith-to-arith{barrett pow2-width},coerce-mod-arith-function-boundaries{pow2-width},reconcile-cast' | veir-interpret | filecheck %s

// The Barrett reduction computes the values of mod_arith.add, sub and mul for moduli q near 2^w
// and 2^(w - 1), with both operands at q - 1. Its multiplier is floor(2^m / q) for the
// intermediate width m, and its product width is 2 * m - k + 1 for the bit width k of q - 1. In
// i8, 127 and 128 have k = 7, and 129 and 255 have k = 8. In i64, 2^63 has k = 63, and 2^63 + 1
// and 2^64 - 1 have k = 64, so the products of mul have 194 and 193 bits, or 256 with pow2-width.
// For each modulus the results are (q - 1) + (q - 1) = q - 2, (q - 1) - (q - 1) = 0, where the
// unreduced result is q, and (q - 1) * (q - 1) = 1. The first run interprets the mod_arith
// program, and the others interpret its lowering with both reductions and both width
// legalizations.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!mod_arith.int<127 : i8>, !mod_arith.int<127 : i8>, !mod_arith.int<127 : i8>, !mod_arith.int<128 : i8>, !mod_arith.int<128 : i8>, !mod_arith.int<128 : i8>, !mod_arith.int<129 : i8>, !mod_arith.int<129 : i8>, !mod_arith.int<129 : i8>, !mod_arith.int<255 : i8>, !mod_arith.int<255 : i8>, !mod_arith.int<255 : i8>, !mod_arith.int<9223372036854775808 : i64>, !mod_arith.int<9223372036854775808 : i64>, !mod_arith.int<9223372036854775808 : i64>, !mod_arith.int<9223372036854775809 : i64>, !mod_arith.int<9223372036854775809 : i64>, !mod_arith.int<9223372036854775809 : i64>, !mod_arith.int<18446744073709551615 : i64>, !mod_arith.int<18446744073709551615 : i64>, !mod_arith.int<18446744073709551615 : i64>)}> ({
    %max127 = "mod_arith.constant"() <{"value" = 126 : i8}> : () -> !mod_arith.int<127 : i8>
    %add127 = "mod_arith.add"(%max127, %max127) : (!mod_arith.int<127 : i8>, !mod_arith.int<127 : i8>) -> !mod_arith.int<127 : i8>
    %sub127 = "mod_arith.sub"(%max127, %max127) : (!mod_arith.int<127 : i8>, !mod_arith.int<127 : i8>) -> !mod_arith.int<127 : i8>
    %mul127 = "mod_arith.mul"(%max127, %max127) : (!mod_arith.int<127 : i8>, !mod_arith.int<127 : i8>) -> !mod_arith.int<127 : i8>
    %max128 = "mod_arith.constant"() <{"value" = 127 : i8}> : () -> !mod_arith.int<128 : i8>
    %add128 = "mod_arith.add"(%max128, %max128) : (!mod_arith.int<128 : i8>, !mod_arith.int<128 : i8>) -> !mod_arith.int<128 : i8>
    %sub128 = "mod_arith.sub"(%max128, %max128) : (!mod_arith.int<128 : i8>, !mod_arith.int<128 : i8>) -> !mod_arith.int<128 : i8>
    %mul128 = "mod_arith.mul"(%max128, %max128) : (!mod_arith.int<128 : i8>, !mod_arith.int<128 : i8>) -> !mod_arith.int<128 : i8>
    %max129 = "mod_arith.constant"() <{"value" = 128 : i8}> : () -> !mod_arith.int<129 : i8>
    %add129 = "mod_arith.add"(%max129, %max129) : (!mod_arith.int<129 : i8>, !mod_arith.int<129 : i8>) -> !mod_arith.int<129 : i8>
    %sub129 = "mod_arith.sub"(%max129, %max129) : (!mod_arith.int<129 : i8>, !mod_arith.int<129 : i8>) -> !mod_arith.int<129 : i8>
    %mul129 = "mod_arith.mul"(%max129, %max129) : (!mod_arith.int<129 : i8>, !mod_arith.int<129 : i8>) -> !mod_arith.int<129 : i8>
    %max255 = "mod_arith.constant"() <{"value" = 254 : i8}> : () -> !mod_arith.int<255 : i8>
    %add255 = "mod_arith.add"(%max255, %max255) : (!mod_arith.int<255 : i8>, !mod_arith.int<255 : i8>) -> !mod_arith.int<255 : i8>
    %sub255 = "mod_arith.sub"(%max255, %max255) : (!mod_arith.int<255 : i8>, !mod_arith.int<255 : i8>) -> !mod_arith.int<255 : i8>
    %mul255 = "mod_arith.mul"(%max255, %max255) : (!mod_arith.int<255 : i8>, !mod_arith.int<255 : i8>) -> !mod_arith.int<255 : i8>
    %max63 = "mod_arith.constant"() <{"value" = 9223372036854775807 : i64}> : () -> !mod_arith.int<9223372036854775808 : i64>
    %add63 = "mod_arith.add"(%max63, %max63) : (!mod_arith.int<9223372036854775808 : i64>, !mod_arith.int<9223372036854775808 : i64>) -> !mod_arith.int<9223372036854775808 : i64>
    %sub63 = "mod_arith.sub"(%max63, %max63) : (!mod_arith.int<9223372036854775808 : i64>, !mod_arith.int<9223372036854775808 : i64>) -> !mod_arith.int<9223372036854775808 : i64>
    %mul63 = "mod_arith.mul"(%max63, %max63) : (!mod_arith.int<9223372036854775808 : i64>, !mod_arith.int<9223372036854775808 : i64>) -> !mod_arith.int<9223372036854775808 : i64>
    %max63p1 = "mod_arith.constant"() <{"value" = 9223372036854775808 : i64}> : () -> !mod_arith.int<9223372036854775809 : i64>
    %add63p1 = "mod_arith.add"(%max63p1, %max63p1) : (!mod_arith.int<9223372036854775809 : i64>, !mod_arith.int<9223372036854775809 : i64>) -> !mod_arith.int<9223372036854775809 : i64>
    %sub63p1 = "mod_arith.sub"(%max63p1, %max63p1) : (!mod_arith.int<9223372036854775809 : i64>, !mod_arith.int<9223372036854775809 : i64>) -> !mod_arith.int<9223372036854775809 : i64>
    %mul63p1 = "mod_arith.mul"(%max63p1, %max63p1) : (!mod_arith.int<9223372036854775809 : i64>, !mod_arith.int<9223372036854775809 : i64>) -> !mod_arith.int<9223372036854775809 : i64>
    %max64 = "mod_arith.constant"() <{"value" = 18446744073709551614 : i64}> : () -> !mod_arith.int<18446744073709551615 : i64>
    %add64 = "mod_arith.add"(%max64, %max64) : (!mod_arith.int<18446744073709551615 : i64>, !mod_arith.int<18446744073709551615 : i64>) -> !mod_arith.int<18446744073709551615 : i64>
    %sub64 = "mod_arith.sub"(%max64, %max64) : (!mod_arith.int<18446744073709551615 : i64>, !mod_arith.int<18446744073709551615 : i64>) -> !mod_arith.int<18446744073709551615 : i64>
    %mul64 = "mod_arith.mul"(%max64, %max64) : (!mod_arith.int<18446744073709551615 : i64>, !mod_arith.int<18446744073709551615 : i64>) -> !mod_arith.int<18446744073709551615 : i64>
    "func.return"(%add127, %sub127, %mul127, %add128, %sub128, %mul128, %add129, %sub129, %mul129, %add255, %sub255, %mul255, %add63, %sub63, %mul63, %add63p1, %sub63p1, %mul63p1, %add64, %sub64, %mul64) : (!mod_arith.int<127 : i8>, !mod_arith.int<127 : i8>, !mod_arith.int<127 : i8>, !mod_arith.int<128 : i8>, !mod_arith.int<128 : i8>, !mod_arith.int<128 : i8>, !mod_arith.int<129 : i8>, !mod_arith.int<129 : i8>, !mod_arith.int<129 : i8>, !mod_arith.int<255 : i8>, !mod_arith.int<255 : i8>, !mod_arith.int<255 : i8>, !mod_arith.int<9223372036854775808 : i64>, !mod_arith.int<9223372036854775808 : i64>, !mod_arith.int<9223372036854775808 : i64>, !mod_arith.int<9223372036854775809 : i64>, !mod_arith.int<9223372036854775809 : i64>, !mod_arith.int<9223372036854775809 : i64>, !mod_arith.int<18446744073709551615 : i64>, !mod_arith.int<18446744073709551615 : i64>, !mod_arith.int<18446744073709551615 : i64>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x7d#8, 0x00#8, 0x01#8, 0x7e#8, 0x00#8, 0x01#8, 0x7f#8, 0x00#8, 0x01#8, 0xfd#8, 0x00#8, 0x01#8, 0x7ffffffffffffffe#64, 0x0000000000000000#64, 0x0000000000000001#64, 0x7fffffffffffffff#64, 0x0000000000000000#64, 0x0000000000000001#64, 0xfffffffffffffffd#64, 0x0000000000000000#64, 0x0000000000000001#64]
