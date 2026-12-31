// RUN: veir-opt %s -p=cse | filecheck %s

// Two binary-field types with the same degree and different modulus tails are different types.
// Common-subexpression elimination (CSE) keeps the two casts of one operand below as two
// operations, because their result types `!binary_field.elem<8, 0x1b>` and
// `!binary_field.elem<8, 0x1d>` differ only in the tail.
"builtin.module"() ({
  %0 = "test.test"() : () -> i8
  %1 = "builtin.unrealized_conversion_cast"(%0) : (i8) -> !binary_field.elem<8, 0x1b>
  %2 = "builtin.unrealized_conversion_cast"(%0) : (i8) -> !binary_field.elem<8, 0x1d>
  "test.test"(%1, %2) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1d>) -> ()
}) : () -> ()

// CHECK:      %[[X:.*]] = "test.test"() : () -> i8
// CHECK-NEXT: %[[A:.*]] = "builtin.unrealized_conversion_cast"(%[[X]]) : (i8) -> !binary_field.elem<8, 0x1b>
// CHECK-NEXT: %[[B:.*]] = "builtin.unrealized_conversion_cast"(%[[X]]) : (i8) -> !binary_field.elem<8, 0x1d>
// CHECK-NEXT: "test.test"(%[[A]], %[[B]]) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1d>) -> ()
