typedef struct Item Item;

struct Item {
    uint32_t value;
    Item *_Nullable next;
};

typedef struct Queue {
    Item *_Nullable head;
    Item *_Nullable tail;
} Queue;

bool queue_push(Queue *_Nonnull queue, uint32_t value)
{
    Item *item = (Item *)calloc(1, sizeof(Item));
    if (item == nullptr) {
        return false;
    }
    item->value = value;
    if (queue->tail == nullptr) {
        queue->head = item;
    } else {
        queue->tail->next = item;
    }
    queue->tail = item;
    return true;
}

bool queue_pop(Queue *_Nonnull queue)
{
    Item *item = queue->head;
    if (item == nullptr) {
        return false;
    }
    queue->head = item->next;
    if (queue->head == nullptr) {
        queue->tail = nullptr;
    }
    free(item);
    return true;
}

bool queue_pop_free_first(Queue *_Nonnull queue)
{
    Item *item = queue->head;
    if (item == nullptr) {
        return false;
    }
    Item *next = item->next;
    free(item);
    queue->head = next;
    if (next == nullptr) {
        queue->tail = nullptr;
    }
    return true;
}

bool queue_pop_check_tail(Queue *_Nonnull queue)
{
    Item *item = queue->head;
    if (item == nullptr) {
        return false;
    }
    if (queue->tail == item) {
        queue->tail = nullptr;
    }
    queue->head = item->next;
    free(item);
    return true;
}

bool queue_pop_value(Queue *_Nonnull queue, uint32_t *_Nonnull value)
{
    Item *item = queue->head;
    if (item == nullptr) {
        return false;
    }
    *value = item->value;
    queue->head = item->next;
    if (queue->head == nullptr) {
        queue->tail = nullptr;
    }
    free(item);
    return true;
}
