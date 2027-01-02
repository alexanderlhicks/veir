// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<64, 0x1b>)}> ({
    %a = "binary_field.constant"() <{ "value" = -1 : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %b = "binary_field.constant"() <{ "value" = 0xca : i8 }> : () -> !binary_field.elem<8, 0x1b>
    %c = "binary_field.constant"() <{ "value" = -9223372036854775807 : i64 }> : () -> !binary_field.elem<64, 0x1b>
    "func.return"(%a, %b, %c) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<64, 0x1b>) -> ()
  }) : () -> ()
}) : () -> ()

// The coefficients are the bits of the two's complement value: -1 is x^7 + ... + x + 1,
// 0xca is stored as -54, and -(2^63 - 1) is x^63 + 1.
// CHECK: Program output: #[0xff#8, 0xca#8, 0x8000000000000001#64]
