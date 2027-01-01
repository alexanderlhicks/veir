// RUN: veir-opt %s -p=cse | filecheck %s

// `cse` merges two `binary_field.mul` operations with the same operands in either order, because
// `mul` is commutative. It merges two `binary_field.pow` operations with equal exponents and
// keeps a `binary_field.pow` with a different exponent apart.
"builtin.module"() ({
  "func.func"() <{function_type = (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> (), sym_name = "main"}> ({
    ^bb0(%a : !binary_field.elem<8, 0x1b>, %b : !binary_field.elem<8, 0x1b>):
      // CHECK:      func.func @main(%[[A:.*]]: !binary_field.elem<8, 0x1b>, %[[B:.*]]: !binary_field.elem<8, 0x1b>) {
      %0 = "binary_field.mul"(%a, %b) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
      %1 = "binary_field.mul"(%b, %a) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
      // CHECK-NEXT: %[[MUL:.*]] = "binary_field.mul"(%[[A]], %[[B]])
      %2 = "binary_field.pow"(%a) <{"exponent" = 5 : ui64}> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
      %3 = "binary_field.pow"(%a) <{"exponent" = 5 : ui64}> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
      %4 = "binary_field.pow"(%a) <{"exponent" = 6 : ui64}> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
      // CHECK-NEXT: %[[FIVE:.*]] = "binary_field.pow"(%[[A]]) <{"exponent" = 5 : ui64}>
      // CHECK-NEXT: %[[SIX:.*]] = "binary_field.pow"(%[[A]]) <{"exponent" = 6 : ui64}>
      "test.test"(%0, %1, %2, %3, %4) : (!binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>, !binary_field.elem<8, 0x1b>) -> ()
      // CHECK-NEXT: "test.test"(%[[MUL]], %[[MUL]], %[[FIVE]], %[[FIVE]], %[[SIX]])
      "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()
