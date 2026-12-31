// RUN: veir-opt %s --print-op-generic | filecheck %s

// A modulus tail written in decimal or with upper-case digits gives the same type, printed in
// lower-case hexadecimal. The parser accepts each use below because it compares the parsed type of
// a use with the type of the definition.
"builtin.module"() ({
  %0 = "test.test"() : () -> !binary_field.elem<8, 27>
  %1 = "test.test"(%0) : (!binary_field.elem<8, 0x1B>) -> !binary_field.elem<64, 0x1B>
  "test.test"(%0, %1) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<64, 27>) -> ()
}) : () -> ()

// CHECK:      %[[A:.*]] = "test.test"() : () -> !binary_field.elem<8, 0x1b>
// CHECK-NEXT: %[[B:.*]] = "test.test"(%[[A]]) : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<64, 0x1b>
// CHECK-NEXT: "test.test"(%[[A]], %[[B]]) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<64, 0x1b>) -> ()
