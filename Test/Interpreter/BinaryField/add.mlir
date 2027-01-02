// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s -p=cse,canonicalize --print-op-generic | veir-interpret | filecheck %s
// RUN: CTREE

// `binary_field.add` returns the sum in GF(2^8) and in GF(2^64), in both operand orders. The
// second run checks that `cse`, which merges the two orders, and `canonicalize` keep the results.
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>)}> ({
    %a = "binary_field.constant"() <{ "value" = 0x57 : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %b = "binary_field.constant"() <{ "value" = 0x83 : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %c = "binary_field.constant"() <{ "value" = 0x01090913877ed8ed : i64 }> : () -> !binary_field.elem<64, 0x1b>
    %d = "binary_field.constant"() <{ "value" = 0x66ab35ac2768468f : i64 }> : () -> !binary_field.elem<64, 0x1b>
    %top = "binary_field.constant"() <{ "value" = 0x8000000000000000 : i64 }> : () -> !binary_field.elem<64, 0x1b>
    %sum = "binary_field.add"(%a, %b) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %swapped = "binary_field.add"(%b, %a) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %double = "binary_field.add"(%a, %a) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %sum64 = "binary_field.add"(%c, %d) : (!binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
    %high = "binary_field.add"(%sum64, %top) : (!binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
    "func.return"(%sum, %swapped, %double, %sum64, %high) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>) -> ()
  }) : () -> ()
}) : () -> ()

// The sum is the exclusive or of the coefficients: 0x57 + 0x83 = 0xd4 (FIPS 197 of 2001, section
// 4.1), and a + a = 0. Adding x^63 sets the top coefficient, and no reduction follows.
// CHECK: Program output: #[0xd4#8, 0xd4#8, 0x00#8, 0x67a23cbfa0169e62#64, 0xe7a23cbfa0169e62#64]
