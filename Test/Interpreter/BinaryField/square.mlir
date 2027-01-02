// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s -p=canonicalize --print-op-generic | veir-interpret | filecheck %s
// RUN: CTREE

// `binary_field.square` returns the square modulo the modulus of its type, in GF(2^8) and in
// GF(2^64). The second run checks that `canonicalize`, which evaluates the squares of the
// constants, keeps the results.
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>)}> ({
    %a = "binary_field.constant"() <{ "value" = 0x57 : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %top = "binary_field.constant"() <{ "value" = 0x80 : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %b = "binary_field.constant"() <{ "value" = 0x01090913877ed8ed : i64 }> : () -> !binary_field.elem<64, 0x1b>
    %top64 = "binary_field.constant"() <{ "value" = 0x8000000000000000 : i64 }> : () -> !binary_field.elem<64, 0x1b>
    %s0 = "binary_field.square"(%a) : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %s1 = "binary_field.square"(%top) : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %s2 = "binary_field.square"(%b) : (!binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
    %s3 = "binary_field.square"(%top64) : (!binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
    "func.return"(%s0, %s1, %s2, %s3) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>) -> ()
  }) : () -> ()
}) : () -> ()

// 0x57 * 0x57 = 0xa5 modulo x^8 + x^4 + x^3 + x + 1. The squares of x^7 and x^63 are x^14 and
// x^126 reduced, the second modulo x^64 + x^4 + x^3 + x + 1.
// CHECK: Program output: #[0xa5#8, 0x9a#8, 0x400e138f579b4f26#64, 0xc00000000000005a#64]
