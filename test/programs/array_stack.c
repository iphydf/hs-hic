typedef struct Stack {
    uint16_t items[64];
    uint32_t count;
} Stack;

bool stack_push(Stack *_Nonnull stack, uint16_t item)
{
    if (stack->count >= 64) {
        return false;
    }
    stack->items[stack->count] = item;
    ++stack->count;
    return true;
}

bool stack_pop(Stack *_Nonnull stack, uint16_t *_Nonnull item)
{
    if (stack->count == 0) {
        return false;
    }
    --stack->count;
    *item = stack->items[stack->count];
    return true;
}

bool stack_pop_minus(Stack *_Nonnull stack, uint16_t *_Nonnull item)
{
    if (stack->count == 0) {
        return false;
    }
    stack->count -= 1;
    *item = stack->items[stack->count];
    return true;
}
