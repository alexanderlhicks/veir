// RUN: VEIR_ROUNDTRIP
// RUN: MLIR_UNREGISTERED_ROUNDTRIP

// The binary-field element type round-trips as a function argument and result, a block argument,
// an operand type and a result type. The types `<1, 0x0>` and `<64, 0xffffffffffffffff>` have the
// smallest modulus tail at degree 1 and the largest modulus tail at degree 64.
"builtin.module"() ({
  "func.func"() <{function_type = (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<64, 0x1b>, sym_name = "main"}> ({
    ^bb0(%x : !binary_field.elem<8, 0x1b>):
      %0 = "test.test"(%x) : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<64, 0x1b>
      %1 = "test.test"() : () -> !binary_field.elem<1, 0x0>
      %2 = "test.test"(%1) : (!binary_field.elem<1, 0x0>) -> !binary_field.elem<64, 0xffffffffffffffff>
      "func.return"(%0) : (!binary_field.elem<64, 0x1b>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK:      "builtin.module"() ({
// CHECK-NEXT:   ^{{.*}}():
// CHECK-NEXT:     "func.func"() <{"function_type" = (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<64, 0x1b>, "sym_name" = "main"}> ({
// CHECK-NEXT:       ^{{.*}}(%[[X:.*]] : !binary_field.elem<8, 0x1b>):
// CHECK-NEXT:         %[[A:.*]] = "test.test"(%[[X]]) : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<64, 0x1b>
// CHECK-NEXT:         %[[B:.*]] = "test.test"() : () -> !binary_field.elem<1, 0x0>
// CHECK-NEXT:         %{{.*}} = "test.test"(%[[B]]) : (!binary_field.elem<1, 0x0>) -> !binary_field.elem<64, 0xffffffffffffffff>
// CHECK-NEXT:         "func.return"(%[[A]]) : (!binary_field.elem<64, 0x1b>) -> ()
// CHECK-NEXT:     }) : () -> ()
// CHECK-NEXT: }) : () -> ()
