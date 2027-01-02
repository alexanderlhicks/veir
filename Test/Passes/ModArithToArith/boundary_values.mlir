// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s --print-op-generic -p='mod-arith-to-arith,coerce-mod-arith-function-boundaries,reconcile-cast' | veir-interpret | filecheck %s
// RUN: veir-opt %s --print-op-generic -p='mod-arith-to-arith{barrett},coerce-mod-arith-function-boundaries,reconcile-cast' | veir-interpret | filecheck %s
// RUN: veir-opt %s --print-op-generic -p='mod-arith-to-arith{pow2-width},coerce-mod-arith-function-boundaries{pow2-width},reconcile-cast' | veir-interpret | filecheck %s --check-prefix=POW2
// RUN: veir-opt %s --print-op-generic -p='mod-arith-to-arith{barrett pow2-width},coerce-mod-arith-function-boundaries{pow2-width},reconcile-cast' | veir-interpret | filecheck %s --check-prefix=POW2

// The lowering of mod_arith.constant, add, sub and mul computes the values of the mod_arith
// operations at the boundary of each range, in the widths 1, 3, 8 and 64. The runs cover the
// reductions full and barrett and both width legalizations.
// The first run interprets the mod_arith program, the others interpret its lowering.
// Modulus 251 in i8: the largest representative is 250. The sum 250 + 250 of add and the sum
// 250 + 251 that sub computes need 9 bits. The product 250 * 250 of mul needs 16 bits.
// Modulus 7 is the largest modulus in i3. With pow2-width its values are stored in i4. The
// product 6 * 6 needs 6 bits.
// Modulus q = 2^64 - 59 is the largest prime below 2^64. The sum (q - 1) + (q - 1) of add and
// the sum (q - 1) + q that sub computes need 65 bits. The product (q - 1) * (q - 1) of mul needs
// 128 bits.
// Modulus 1 is the only modulus in i1, and every value modulo 1 is 0. The widths 1 and 64 are
// powers of two, so pow2-width keeps them.
// The POW2 line checks the two pow2-width runs, and the CHECK line checks the other three.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<7 : i3>, !mod_arith.int<7 : i3>, !mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<1 : i1>, !mod_arith.int<1 : i1>, !mod_arith.int<1 : i1>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<7 : i3>, !mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<1 : i1>)}> ({
    %zero = "mod_arith.constant"() <{"value" = 0 : i8}> : () -> !mod_arith.int<251 : i8>
    %one = "mod_arith.constant"() <{"value" = 1 : i8}> : () -> !mod_arith.int<251 : i8>
    %max = "mod_arith.constant"() <{"value" = 250 : i8}> : () -> !mod_arith.int<251 : i8>
    // 255 mod 251 = 4, and -128 mod 251 = 123
    %wide = "mod_arith.constant"() <{"value" = 255 : i8}> : () -> !mod_arith.int<251 : i8>
    %neg = "mod_arith.constant"() <{"value" = -128 : i8}> : () -> !mod_arith.int<251 : i8>
    // 0 + 0 = 0, 250 + 1 = 0, 250 + 250 = 249
    %add0 = "mod_arith.add"(%zero, %zero) : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    %add1 = "mod_arith.add"(%max, %one) : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    %add2 = "mod_arith.add"(%max, %max) : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    // 0 - 250 = 1, 250 - 0 = 250, 250 - 250 = 0
    %sub0 = "mod_arith.sub"(%zero, %max) : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    %sub1 = "mod_arith.sub"(%max, %zero) : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    %sub2 = "mod_arith.sub"(%max, %max) : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    // modulo 7: 6 + 6 = 5, 0 - 6 = 1
    %six = "mod_arith.constant"() <{"value" = 6 : i3}> : () -> !mod_arith.int<7 : i3>
    %nil = "mod_arith.constant"() <{"value" = 0 : i3}> : () -> !mod_arith.int<7 : i3>
    %add3 = "mod_arith.add"(%six, %six) : (!mod_arith.int<7 : i3>, !mod_arith.int<7 : i3>) -> !mod_arith.int<7 : i3>
    %sub3 = "mod_arith.sub"(%nil, %six) : (!mod_arith.int<7 : i3>, !mod_arith.int<7 : i3>) -> !mod_arith.int<7 : i3>
    // modulo q = 2^64 - 59: 18446744073709551615 = 2^64 - 1 and 2^64 - 1 mod q = 58,
    // (q - 1) + (q - 1) = q - 2, 0 - (q - 1) = 1, (q - 1) - 0 = q - 1
    %max64 = "mod_arith.constant"() <{"value" = 18446744073709551556 : i64}> : () -> !mod_arith.int<18446744073709551557 : i64>
    %wide64 = "mod_arith.constant"() <{"value" = 18446744073709551615 : i64}> : () -> !mod_arith.int<18446744073709551557 : i64>
    %nil64 = "mod_arith.constant"() <{"value" = 0 : i64}> : () -> !mod_arith.int<18446744073709551557 : i64>
    %add4 = "mod_arith.add"(%max64, %max64) : (!mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<18446744073709551557 : i64>) -> !mod_arith.int<18446744073709551557 : i64>
    %sub4 = "mod_arith.sub"(%nil64, %max64) : (!mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<18446744073709551557 : i64>) -> !mod_arith.int<18446744073709551557 : i64>
    %sub5 = "mod_arith.sub"(%max64, %nil64) : (!mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<18446744073709551557 : i64>) -> !mod_arith.int<18446744073709551557 : i64>
    // modulo 1: 1 mod 1 = 0, 0 + 0 = 0, 0 - 0 = 0
    %bit = "mod_arith.constant"() <{"value" = 1 : i1}> : () -> !mod_arith.int<1 : i1>
    %add5 = "mod_arith.add"(%bit, %bit) : (!mod_arith.int<1 : i1>, !mod_arith.int<1 : i1>) -> !mod_arith.int<1 : i1>
    %sub6 = "mod_arith.sub"(%bit, %bit) : (!mod_arith.int<1 : i1>, !mod_arith.int<1 : i1>) -> !mod_arith.int<1 : i1>
    // 0 * 250 = 0, 250 * 1 = 250, 250 * 250 = 249 * 251 + 1
    %mul0 = "mod_arith.mul"(%zero, %max) : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    %mul1 = "mod_arith.mul"(%max, %one) : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    %mul2 = "mod_arith.mul"(%max, %max) : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    // modulo 7: 6 * 6 = 5 * 7 + 1
    %mul3 = "mod_arith.mul"(%six, %six) : (!mod_arith.int<7 : i3>, !mod_arith.int<7 : i3>) -> !mod_arith.int<7 : i3>
    // modulo q: (q - 1) * (q - 1) = 1, (q - 1) * 58 = q - 58
    %mul4 = "mod_arith.mul"(%max64, %max64) : (!mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<18446744073709551557 : i64>) -> !mod_arith.int<18446744073709551557 : i64>
    %mul5 = "mod_arith.mul"(%max64, %wide64) : (!mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<18446744073709551557 : i64>) -> !mod_arith.int<18446744073709551557 : i64>
    // modulo 1: 0 * 0 = 0
    %mul6 = "mod_arith.mul"(%bit, %bit) : (!mod_arith.int<1 : i1>, !mod_arith.int<1 : i1>) -> !mod_arith.int<1 : i1>
    "func.return"(%zero, %max, %wide, %neg, %add0, %add1, %add2, %sub0, %sub1, %sub2, %add3, %sub3, %max64, %wide64, %add4, %sub4, %sub5, %bit, %add5, %sub6, %mul0, %mul1, %mul2, %mul3, %mul4, %mul5, %mul6) : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<7 : i3>, !mod_arith.int<7 : i3>, !mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<1 : i1>, !mod_arith.int<1 : i1>, !mod_arith.int<1 : i1>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<7 : i3>, !mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<18446744073709551557 : i64>, !mod_arith.int<1 : i1>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x00#8, 0xfa#8, 0x04#8, 0x7b#8, 0x00#8, 0x00#8, 0xf9#8, 0x01#8, 0xfa#8, 0x00#8, 0x5#3, 0x1#3, 0xffffffffffffffc4#64, 0x000000000000003a#64, 0xffffffffffffffc3#64, 0x0000000000000001#64, 0xffffffffffffffc4#64, 0x0#1, 0x0#1, 0x0#1, 0x00#8, 0xfa#8, 0x01#8, 0x1#3, 0x0000000000000001#64, 0xffffffffffffff8b#64, 0x0#1]
// POW2:  Program output: #[0x00#8, 0xfa#8, 0x04#8, 0x7b#8, 0x00#8, 0x00#8, 0xf9#8, 0x01#8, 0xfa#8, 0x00#8, 0x5#4, 0x1#4, 0xffffffffffffffc4#64, 0x000000000000003a#64, 0xffffffffffffffc3#64, 0x0000000000000001#64, 0xffffffffffffffc4#64, 0x0#1, 0x0#1, 0x0#1, 0x00#8, 0xfa#8, 0x01#8, 0x1#4, 0x0000000000000001#64, 0xffffffffffffff8b#64, 0x0#1]
