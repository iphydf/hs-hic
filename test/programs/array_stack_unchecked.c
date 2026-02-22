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

uint16_t stack_top(const Stack *_Nonnull stack)
{
    return stack->items[stack->count]; // error: stack->count may be out of bounds of stack->items: it can be from 0 to 4294967295, and buffer size is 64
}

uint16_t stack_pop(Stack *_Nonnull stack)
{
    --stack->count;
    return stack->items[stack->count]; // error: stack->count may be out of bounds of stack->items: it can be from 0 to 4294967295, and buffer size is 64
}
