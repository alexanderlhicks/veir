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

// CHECK:      %[[A:.*]] = "test.test"() : () -> !binary_field.elem<16777215, 0x3>
// CHECK-NEXT: %[[C:.*]] = "binary_field.constant"() <{"value" = 1 : i16777215}>
// CHECK-NEXT: %[[ADD:.*]] = "binary_field.add"(%[[A]], %[[C]])
// CHECK-NEXT: %[[MUL:.*]] = "binary_field.mul"(%[[A]], %[[ADD]])
// CHECK-NEXT: %[[SQUARE:.*]] = "binary_field.square"(%[[MUL]])
// CHECK-NEXT: %[[INV:.*]] = "binary_field.inv"(%[[SQUARE]])
// CHECK-NEXT: %{{.*}} = "binary_field.pow"(%[[INV]]) <{"exponent" = 3 : ui64}>
