// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s --print-op-generic -p='mod-arith-to-arith,coerce-mod-arith-function-boundaries,reconcile-cast' | veir-interpret | filecheck %s
// RUN: veir-opt %s --print-op-generic -p='mod-arith-to-arith{pow2-width},coerce-mod-arith-function-boundaries{pow2-width},reconcile-cast' | veir-interpret | filecheck %s
// RUN: veir-opt %s --print-op-generic -p='mod-arith-to-arith{barrett},coerce-mod-arith-function-boundaries,reconcile-cast' | veir-interpret | filecheck %s
// RUN: veir-opt %s --print-op-generic -p='mod-arith-to-arith{barrett pow2-width},coerce-mod-arith-function-boundaries{pow2-width},reconcile-cast' | veir-interpret | filecheck %s

// The Barrett reduction and the full reduction agree on operands outside [0, q), which
// operations tagged reduction = "none" produce. The unreduced results below reach 504 for the
// modulus 7 and 2916 for the modulus 3, far above q. The first run interprets the mod_arith
// program, and the others interpret its lowering with both reductions and both width
// legalizations.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!mod_arith.int<7 : i8>, !mod_arith.int<7 : i8>, !mod_arith.int<7 : i8>, !mod_arith.int<7 : i8>, !mod_arith.int<7 : i8>, !mod_arith.int<3 : i8>, !mod_arith.int<3 : i8>, !mod_arith.int<3 : i8>)}> ({
    %six = "mod_arith.constant"() <{"value" = 6 : i8}> : () -> !mod_arith.int<7 : i8>
    // Without reduction these lower to 36, 216 and 252, which are 1, 6 and 0 modulo 7.
    %p = "mod_arith.mul"(%six, %six) {"reduction" = "none"} : (!mod_arith.int<7 : i8>, !mod_arith.int<7 : i8>) -> !mod_arith.int<7 : i8>
    %c = "mod_arith.mul"(%p, %six) {"reduction" = "none"} : (!mod_arith.int<7 : i8>, !mod_arith.int<7 : i8>) -> !mod_arith.int<7 : i8>
    %d = "mod_arith.add"(%c, %p) {"reduction" = "none"} : (!mod_arith.int<7 : i8>, !mod_arith.int<7 : i8>) -> !mod_arith.int<7 : i8>
    // 36 + 6 = 42, 36 + 36 = 72, 252 + 252 = 504, 36 * 36 = 1296 and 216 + 7 - 6 = 217.
    %in = "mod_arith.add"(%p, %six) : (!mod_arith.int<7 : i8>, !mod_arith.int<7 : i8>) -> !mod_arith.int<7 : i8>
    %add = "mod_arith.add"(%p, %p) : (!mod_arith.int<7 : i8>, !mod_arith.int<7 : i8>) -> !mod_arith.int<7 : i8>
    %wide = "mod_arith.add"(%d, %d) : (!mod_arith.int<7 : i8>, !mod_arith.int<7 : i8>) -> !mod_arith.int<7 : i8>
    %mul = "mod_arith.mul"(%p, %p) : (!mod_arith.int<7 : i8>, !mod_arith.int<7 : i8>) -> !mod_arith.int<7 : i8>
    %sub = "mod_arith.sub"(%c, %six) : (!mod_arith.int<7 : i8>, !mod_arith.int<7 : i8>) -> !mod_arith.int<7 : i8>
    // Without reduction x lowers to 54 = (4 + 2) * (4 * 2) + (4 + 2), which is 0 modulo 3.
    // The results are x + 0 = 54, x - 0 = 54 + 3 - 0 = 57 and x * x = 2916.
    %two = "mod_arith.constant"() <{"value" = 2 : i8}> : () -> !mod_arith.int<3 : i8>
    %zero = "mod_arith.constant"() <{"value" = 0 : i8}> : () -> !mod_arith.int<3 : i8>
    %four = "mod_arith.mul"(%two, %two) {"reduction" = "none"} : (!mod_arith.int<3 : i8>, !mod_arith.int<3 : i8>) -> !mod_arith.int<3 : i8>
    %x6 = "mod_arith.add"(%four, %two) {"reduction" = "none"} : (!mod_arith.int<3 : i8>, !mod_arith.int<3 : i8>) -> !mod_arith.int<3 : i8>
    %x8 = "mod_arith.mul"(%four, %two) {"reduction" = "none"} : (!mod_arith.int<3 : i8>, !mod_arith.int<3 : i8>) -> !mod_arith.int<3 : i8>
    %x48 = "mod_arith.mul"(%x6, %x8) {"reduction" = "none"} : (!mod_arith.int<3 : i8>, !mod_arith.int<3 : i8>) -> !mod_arith.int<3 : i8>
    %x = "mod_arith.add"(%x48, %x6) {"reduction" = "none"} : (!mod_arith.int<3 : i8>, !mod_arith.int<3 : i8>) -> !mod_arith.int<3 : i8>
    %xadd = "mod_arith.add"(%x, %zero) : (!mod_arith.int<3 : i8>, !mod_arith.int<3 : i8>) -> !mod_arith.int<3 : i8>
    %xsub = "mod_arith.sub"(%x, %zero) : (!mod_arith.int<3 : i8>, !mod_arith.int<3 : i8>) -> !mod_arith.int<3 : i8>
    %xmul = "mod_arith.mul"(%x, %x) : (!mod_arith.int<3 : i8>, !mod_arith.int<3 : i8>) -> !mod_arith.int<3 : i8>
    "func.return"(%in, %add, %wide, %mul, %sub, %xadd, %xsub, %xmul) : (!mod_arith.int<7 : i8>, !mod_arith.int<7 : i8>, !mod_arith.int<7 : i8>, !mod_arith.int<7 : i8>, !mod_arith.int<7 : i8>, !mod_arith.int<3 : i8>, !mod_arith.int<3 : i8>, !mod_arith.int<3 : i8>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x00#8, 0x02#8, 0x00#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
