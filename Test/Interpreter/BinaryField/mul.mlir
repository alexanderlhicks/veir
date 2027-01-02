// RUN: veir-interpret %s | filecheck %s
// RUN: veir-opt %s -p=cse,canonicalize --print-op-generic | veir-interpret | filecheck %s
// RUN: CTREE

// `binary_field.mul` returns the product modulo the modulus of its type, for two moduli of degree 8,
// one of degree 64 and one of degree 3. The test also multiplies the first pair in the other order.
// The second run checks that `cse`, which merges the two orders, and `canonicalize` keep the results.
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1d>, !binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>, !binary_field.elem<3, 0x3>)}> ({
    %a = "binary_field.constant"() <{ "value" = 0x57 : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %b = "binary_field.constant"() <{ "value" = 0x83 : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %top = "binary_field.constant"() <{ "value" = 0x80 : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %x = "binary_field.constant"() <{ "value" = 0x02 : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %c = "binary_field.constant"() <{ "value" = 0x57 : i8 }> : () -> !binary_field.elem<8, 0x1d>
    %d = "binary_field.constant"() <{ "value" = 0x83 : i8 }> : () -> !binary_field.elem<8, 0x1d>
    %e = "binary_field.constant"() <{ "value" = 0x01090913877ed8ed : i64 }> : () -> !binary_field.elem<64, 0x1b>
    %f = "binary_field.constant"() <{ "value" = 0x66ab35ac2768468f : i64 }> : () -> !binary_field.elem<64, 0x1b>
    %top64 = "binary_field.constant"() <{ "value" = 0x8000000000000000 : i64 }> : () -> !binary_field.elem<64, 0x1b>
    %x64 = "binary_field.constant"() <{ "value" = 0x02 : i64 }> : () -> !binary_field.elem<64, 0x1b>
    %top3 = "binary_field.constant"() <{ "value" = 0x4 : i3 }> : () -> !binary_field.elem<3, 0x3>
    %x3 = "binary_field.constant"() <{ "value" = 0x2 : i3 }> : () -> !binary_field.elem<3, 0x3>
    %product = "binary_field.mul"(%a, %b) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %swapped = "binary_field.mul"(%b, %a) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %reduced = "binary_field.mul"(%top, %x) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
    %other = "binary_field.mul"(%c, %d) : (!binary_field.elem<8, 0x1d>, !binary_field.elem<8, 0x1d>) -> !binary_field.elem<8, 0x1d>
    %product64 = "binary_field.mul"(%e, %f) : (!binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
    %reduced64 = "binary_field.mul"(%top64, %x64) : (!binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>) -> !binary_field.elem<64, 0x1b>
    %reduced3 = "binary_field.mul"(%top3, %x3) : (!binary_field.elem<3, 0x3>, !binary_field.elem<3, 0x3>) -> !binary_field.elem<3, 0x3>
    "func.return"(%product, %swapped, %reduced, %other, %product64, %reduced64, %reduced3) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1d>, !binary_field.elem<64, 0x1b>, !binary_field.elem<64, 0x1b>, !binary_field.elem<3, 0x3>) -> ()
  }) : () -> ()
}) : () -> ()

// 0x57 * 0x83 = 0xc1 modulo x^8 + x^4 + x^3 + x + 1 (FIPS 197 of 2001, section 4.2), and
// x^7 * x = x^8, which reduces to x^4 + x^3 + x + 1 = 0x1b. Modulo x^8 + x^4 + x^3 + x^2 + 1 the
// first product is 0x31. Modulo x^64 + x^4 + x^3 + x + 1, the carry-less product of the two 64-bit
// constants reduces to 0x50c4519dc383744a, and x^63 * x = x^64 reduces to 0x1b as well. Modulo
// x^3 + x + 1, x^2 * x = x^3 reduces to x + 1 = 0x3.
// CHECK: Program output: #[0xc1#8, 0xc1#8, 0x1b#8, 0x31#8, 0x50c4519dc383744a#64, 0x000000000000001b#64, 0x3#3]
