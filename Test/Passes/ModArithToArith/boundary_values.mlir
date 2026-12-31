// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s --print-op-generic -p='mod-arith-to-arith,coerce-mod-arith-function-boundaries,reconcile-cast' | veir-interpret | filecheck %s
// RUN: veir-opt %s --print-op-generic -p='mod-arith-to-arith{barrett},coerce-mod-arith-function-boundaries,reconcile-cast' | veir-interpret | filecheck %s
// RUN: veir-opt %s --print-op-generic -p='mod-arith-to-arith{pow2-width},coerce-mod-arith-function-boundaries{pow2-width},reconcile-cast' | veir-interpret | filecheck %s --check-prefix=POW2
// RUN: veir-opt %s --print-op-generic -p='mod-arith-to-arith{barrett pow2-width},coerce-mod-arith-function-boundaries{pow2-width},reconcile-cast' | veir-interpret | filecheck %s --check-prefix=POW2

// The lowering of mod_arith.constant, add and sub computes the values of the mod_arith
// operations at the boundary of each range. The runs cover the reductions full and barrett and
// both width legalizations.
// The first run interprets the mod_arith program, the others interpret its lowering.
// Modulus 251 in i8: the largest representative is 250. The sum 250 + 250 of add and the sum
// 250 + 251 that sub computes need 9 bits.
// Modulus 7 is the largest modulus in i3. With pow2-width its values are stored in i4. The
// POW2 line checks the two pow2-width runs, and the CHECK line checks the other three.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<7 : i3>, !mod_arith.int<7 : i3>)}> ({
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
    "func.return"(%zero, %max, %wide, %neg, %add0, %add1, %add2, %sub0, %sub1, %sub2, %add3, %sub3) : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>, !mod_arith.int<7 : i3>, !mod_arith.int<7 : i3>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x00#8, 0xfa#8, 0x04#8, 0x7b#8, 0x00#8, 0x00#8, 0xf9#8, 0x01#8, 0xfa#8, 0x00#8, 0x5#3, 0x1#3]
// POW2:  Program output: #[0x00#8, 0xfa#8, 0x04#8, 0x7b#8, 0x00#8, 0x00#8, 0xf9#8, 0x01#8, 0xfa#8, 0x00#8, 0x5#4, 0x1#4]
