// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s -p=canonicalize --print-op-generic | veir-interpret | filecheck %s

// `binary_field.pow` returns the power of its operand with its `exponent`, an unsigned integer of
// 64 bits: 1 at the exponent 0 for every operand, 0 included, and the powers at the exponents up
// to 2^64 - 1. The second run checks that `canonicalize`, which evaluates the powers of the
// constants, keeps the results. The test has no CTree run, which takes more than a minute on
// this program.
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>)}> ({
    %a = "binary_field.constant"() <{ "value" = 0x57 : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %zero = "binary_field.constant"() <{ "value" = 0 : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %b = "binary_field.constant"() <{ "value" = 0x01090913877ed8ed : i64 }> : () -> !binary_field.elem<64, 0x1b>
    %p0 = "binary_field.pow"(%a) <{ "exponent" = 0 : ui64 }> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %p1 = "binary_field.pow"(%zero) <{ "exponent" = 0 : ui64 }> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %p2 = "binary_field.pow"(%zero) <{ "exponent" = 5 : ui64 }> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %p3 = "binary_field.pow"(%a) <{ "exponent" = 1 : ui64 }> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %p4 = "binary_field.pow"(%a) <{ "exponent" = 5 : ui64 }> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %p5 = "binary_field.pow"(%a) <{ "exponent" = 254 : ui64 }> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %p6 = "binary_field.pow"(%a) <{ "exponent" = 255 : ui64 }> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %p7 = "binary_field.pow"(%a) <{ "exponent" = 0xdeadbeefcafef00d : ui64 }> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %p8 = "binary_field.pow"(%b) <{ "exponent" = 5 : ui64 }> : (!binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
    %p9 = "binary_field.pow"(%b) <{ "exponent" = 0xfffffffffffffffe : ui64 }> : (!binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
    %p10 = "binary_field.pow"(%b) <{ "exponent" = 18446744073709551615 : ui64 }> : (!binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
    "func.return"(%p0, %p1, %p2, %p3, %p4, %p5, %p6, %p7, %p8, %p9, %p10) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>) -> ()
  }) : () -> ()
}) : () -> ()

// a^0 = 1 for every a, and 0^5 = 0. In GF(2^n), a^(2^n - 2) is the inverse of a != 0 and
// a^(2^n - 1) = 1: 0x57 * 0xbf = 0x01 in GF(2^8), and the tenth result is the inverse of the same
// element in inv.mlir. The exponent 0xdeadbeefcafef00d is above 2^63 and above the order 255 of
// the group of GF(2^8). The last exponent, 2^64 - 1, is the largest.
// CHECK: Program output: #[0x01#8, 0x01#8, 0x00#8, 0x57#8, 0x94#8, 0xbf#8, 0x01#8, 0x26#8, 0x2922c969b96878ae#64, 0xe47675eda8faf6c1#64, 0x0000000000000001#64]
