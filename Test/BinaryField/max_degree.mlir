// RUN: veir-opt %s | filecheck %s

// The verifier of every binary_field operation accepts the largest degree, 16777215.
"builtin.module"() ({
  %a = "test.test"() : () -> !binary_field.elem<16777215, 0x3>
  %0 = "binary_field.constant"() <{"value" = 1 : i16777215}> : () -> !binary_field.elem<16777215, 0x3>
  %1 = "binary_field.add"(%a, %0) : (!binary_field.elem<16777215, 0x3>, !binary_field.elem<16777215, 0x3>) -> !binary_field.elem<16777215, 0x3>
  %2 = "binary_field.mul"(%a, %1) : (!binary_field.elem<16777215, 0x3>, !binary_field.elem<16777215, 0x3>) -> !binary_field.elem<16777215, 0x3>
  %3 = "binary_field.square"(%2) : (!binary_field.elem<16777215, 0x3>) -> !binary_field.elem<16777215, 0x3>
  %4 = "binary_field.inv"(%3) : (!binary_field.elem<16777215, 0x3>) -> !binary_field.elem<16777215, 0x3>
  %5 = "binary_field.pow"(%4) <{"exponent" = 3 : ui64}> : (!binary_field.elem<16777215, 0x3>) -> !binary_field.elem<16777215, 0x3>
}) : () -> ()

// CHECK: "binary_field.constant"() <{"value" = 1 : i16777215}>
// CHECK: "binary_field.add"
// CHECK: "binary_field.mul"
// CHECK: "binary_field.square"
// CHECK: "binary_field.inv"
// CHECK: "binary_field.pow"
