// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s -p=canonicalize --print-op-generic | veir-interpret | filecheck %s

// `binary_field.inv` returns the power `a ^ (2 ^ n - 2)` of its operand `a` at degree `n`, and 0
// at 0. In GF(2^8) and GF(2^64) that is the inverse of `a != 0`: the fourth result multiplies an
// element by its inverse. The second run checks that `canonicalize`, which evaluates the
// operations on the constants, keeps the results. The test has no CTree run, which takes more
// than a minute on this program.
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>)}> ({
    %a = "binary_field.constant"() <{ "value" = 0x53 : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %zero = "binary_field.constant"() <{ "value" = 0 : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %one = "binary_field.constant"() <{ "value" = 1 : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %x = "binary_field.constant"() <{ "value" = 0x02 : i64 }> : () -> !binary_field.elem<64, 0x1b>
    %b = "binary_field.constant"() <{ "value" = 0x01090913877ed8ed : i64 }> : () -> !binary_field.elem<64, 0x1b>
    %i0 = "binary_field.inv"(%a) : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %i1 = "binary_field.inv"(%zero) : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %i2 = "binary_field.inv"(%one) : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %check = "binary_field.mul"(%a, %i0) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %i3 = "binary_field.inv"(%x) : (!binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
    %i4 = "binary_field.inv"(%b) : (!binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
    "func.return"(%i0, %i1, %i2, %check, %i3, %i4) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>) -> ()
  }) : () -> ()
}) : () -> ()

// 0x53 * 0xca = 0x01 modulo x^8 + x^4 + x^3 + x + 1: the fourth result is this product. The
// inverse of x modulo x^64 + x^4 + x^3 + x + 1 is x^63 + x^3 + x^2 + 1. The product
// x * (x^63 + x^3 + x^2 + 1) is x^64 + x^4 + x^3 + x, which reduces to 1.
// CHECK: Program output: #[0xca#8, 0x00#8, 0x01#8, 0x01#8, 0x800000000000000d#64, 0xe47675eda8faf6c1#64]
